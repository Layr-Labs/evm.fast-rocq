From Candidate Require Import ProofBatch0092 ProofBatch0094 ProofBatch0093 ProofBatch0107 ProofBatch0099 ProofBatch0089 ProofBatch0090 ProofBatch0000 ProofBatch0035 ProofBatch0016 ProofBatch0019 ProofBatch0006 ProofBatch0054 ProofBatch0057 ProofBatch0003 ProofBatch0022 ProofBatch0023 ProofBatch0007 ProofBatch0042 ProofBatch0077 ProofBatch0014 ProofBatch0062 ProofBatch0113 ProofBatch0071 ProofBatch0080 ProofBatch0102 ProofBatch0075 ProofBatch0047 ProofBatch0105 ProofBatch0084 ProofBatch0066 ProofBatch0081 ProofBatch0027 ProofBatch0058 ProofBatch0001 ProofBatch0083 ProofBatch0005 ProofBatch0082 ProofBatch0015 ProofBatch0026 ProofBatch0110 ProofBatch0097 ProofBatch0076 ProofBatch0045 ProofBatch0091 ProofBatch0043 ProofBatch0044 ProofBatch0096 ProofBatch0100 ProofBatch0086 ProofBatch0101 ProofBatch0073 ProofBatch0013 ProofBatch0088 ProofBatch0056 ProofBatch0055 ProofBatch0067 ProofBatch0065 ProofBatch0060 ProofBatch0009 ProofBatch0024 ProofBatch0059 ProofBatch0004 ProofBatch0028 ProofBatch0072 ProofBatch0036 ProofBatch0095 ProofBatch0018 ProofBatch0046 ProofBatch0063 ProofBatch0069 ProofBatch0051 ProofBatch0104 ProofBatch0078 ProofBatch0111 ProofBatch0079 ProofBatch0070 ProofBatch0103 ProofBatch0068 ProofBatch0038 ProofBatch0074 ProofBatch0053 ProofBatch0030 ProofBatch0012 ProofBatch0052 ProofBatch0061 ProofBatch0037 ProofBatch0034 ProofBatch0112 ProofBatch0049 ProofBatch0011 ProofBatch0020 ProofBatch0087 ProofBatch0085 ProofBatch0064 ProofBatch0098.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.

Module QdCx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qqx Q1H QiF QhR QbG4 Qpx QbG5 Q4v QcI6 Qvg QdA QT Qan QaK Qdi Qa1 Qbj Qca Qak QaD QbE Qa5 QaQ Qcy Qbp Qai QaH QcO QJ QN Qkf QG Qay Qeu.
Import Qcbl Qb35 Qc4k QR6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import QdCw QcuT Qtj QaRc Qpa QdZ Qaz QaIM.
Theorem YhOg start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n pl ->Ya9 start pl ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Yq7 head cut ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
Yek bs tx msg fence first x /\Yfj x bs pl rows n bo arr tx log buf address msg fence first lo /\
(1<clock x -> Yw0 x msg) /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)Yd2=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
w2n pl+64<=w2n bs ->
YbbS start head cut bs pl rows n bo arr tx log buf address msg fence first lo YbTB ->
YbbS start head cut bs pl rows n bo arr tx log buf address msg fence first lo Ya1X.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After Le Prior Credit Snap PL Other x y j Pr On Run Next End Meter Sep Bank W Cases.

pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)84)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(sload_partition _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx & Targets & Pack & Clear & kb & Kpl & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in *.
exact(Ylef input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop
D U P Sys Path Time Floor Nib O BA Low Gap Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End QdCx.

Module QdCy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbOz Qpx Qax2 QbjJ QnJ Qb3V QdA Qas Qke Qgw Qia Qb8 QeJ QaK Qdi Qa1 Qbj Qca Qak Qcc QaE QbQ Qaj Qc6 Qp1 QbE Qa5 QQ QaQ QbS Qcy Qab Qai QaH Qsl Qor QJ Qac Qag QTj QeX Qaa QN QG Qay Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.

 
Lemma YiXk input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=Yfk start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbL start x ->source_work YI YU(dec_clock x)=Some j ->
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
let en:=Ybj(Ya2(dec_clock x))pc in
(forall root stack ev rec tail l u,
YaK(dec_clock x)ev rec tail ->
reached QG.entry_call start Yz en ->
nested_frames root stack((ev,rec)::tail) ->
rj_inv en ev rec tail l bs tx msg fence first en ->Yab en ev ->
evaluate(Yz,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u /\Yab u ev) /\
Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u /\
(YYQ en tail bs pl rows n bo arr tx log buf address msg fence first lo ->
YYQ u tail bs pl rows n bo arr tx log buf address msg fence first lo)) ->
Head y /\YbL start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof Live as(Rd & _ & _).
pose proof Rd as((B & X) & CR).
pose proof B as(ev & rec & tail & root & stack & L & Nest & Spill & Launch & _).
pose proof(proj1 L)as(Ev & Cur & _).
assert(Cs:YaK(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l & Xs) & _).
destruct(Yi0(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first Nest eq_refl
(conj Xs(conj(CR ev rec tail Cs)(fun addr _=>eq_refl))))as(Xen & Cen & _).
assert(Buf:Yab en ev).
{ destruct Bx as(e & r & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold YD in E,Ev;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
pose proof(fun u Site=>Body root stack ev rec tail l u Cs Site Nest(conj Xen(conj Cen(fun a _=>eq_refl)))Buf)as Effects.
split.
2:{ apply(YbhZ input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf' Fe Gap.
pose proof(proj1(proj1 Xen))as(E & R & _).
change(Yaw en child prev)in S.
pose proof(proj1 S)as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
destruct(Effects u Site Call)as((((St & _) & _ & Obs) & Buffer) & _).
exact(conj(conj St Obs)Buffer). }
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(YlC _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct(Ynt(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(Effects u Site Call)as(((Xu & Cu & Ob) & _) & Owned & Rows).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycn y bs tx msg fence first((ev,rec)::tail))
by exact(Yk0 u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(Yhz u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:YdV(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yl y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YbjO start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].

destruct(YTB start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp & _).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End(YeWD u _ _ _ _ _ _ _ _ _ _ _ _ Owned)). }
intros e r tail'(E & R & Ch).
pose proof(proj1(proj1 Xy))as(Et & Crt & _).
unfold YD in Et;rewrite Et in E;injection E as <-;rewrite Crt in R;injection R as <-.
pose proof(Ylb y ev rec _ Sp _ Ch)as Agree;injection Agree as <-.
apply(YalB u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
apply Rows.
exact(YalB(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo
eq_refl(proj2(proj2 Live)ev rec tail Cs)).
Qed.
End QdCy.

Module Qba7.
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
Import QaA QK8 Qb9 QVU QT QU Qan Qaj QMX QQ QbZ Qsk Qn5 QTy Qab Qai QJ Qh5 Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YeMO sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Ykz s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: YFA(Yh guestFn_get_account_optional)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW(Rm & Ro & Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(Y0k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yaa4 en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)
as(Post & Own & Keep).
split;[exact(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply Keep;split;[unfold YA in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)].
Qed.

Theorem Yb87 sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Ykz s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)as(Post & Own & Keep).
split;[exact(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply Keep;split;[unfold YA in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)].
Qed.
End Qba7.

Module Qc4u.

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
Import list.
Import pan_commonProps.
Import QhC QbDh QbS3 QaAn Qba7 QK8 Qtj Qb9 Qpa QaOG QCE QaC7 Qas QT QU Qan Qp7 QaD QQ QbZ Qsk Qn5 Q0P Qab Qai QJ QeR Qac Qaa QN QG QCw QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem Ylh0 sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
account_key_phase true s tx target ->YeJ s bs target ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(YDZ s ->YDZ en) /\Ykz s en bs tx msg fence first sel /\mapped en /\G en /\R en /\Ya en(strlit "addr")target /\
Ya en(strlit "key")kb /\Ya en(strlit "outer")address /\
YEU en tx prior log kb address lo items hp outer registry count /\
evaluate(Yqn,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(Y9k s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcK x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YbnT input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:Ykz s after bs tx msg fence first sel).
{ apply(YhT s account after bs tx msg fence first sel(YnN s account bs tx msg fence first sel Entry)).
exact(YeMO sel input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
U P Read ltac:(lia)ltac:(lia)target(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YahU head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(YhT s after x bs tx msg fence first sel Save(YnN after x bs tx msg fence first sel E))|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem Yief sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Yb4 s bs tx msg fence first target ->YbS s bs tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(YDZ s ->YDZ en) /\Ykz s en bs tx msg fence first sel /\mapped en /\G en /\R en /\Ya en(strlit "addr")target /\
Ya en(strlit "key")kb /\Ya en(strlit "outer")address /\
YEU en tx prior log kb address lo items hp outer registry count /\
evaluate(Yqn,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(Y9k s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcK x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya1 s account bs tx msg fence first Entry)as Pre.
destruct(YkJ account bs tx msg fence first target
(Yb2 s account bs tx msg fence first target Pre Created)
(YdD s account bs tx Entry Ix))as(Phase & Block).
destruct(Yb86 input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:Ykz s after bs tx msg fence first sel).
{ apply(YhT s account after bs tx msg fence first sel(YnN s account bs tx msg fence first sel Entry)).
exact(Yb87 sel input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
U P Read ltac:(lia)ltac:(lia)target Phase
Block Arg
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YahU head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(YhT s after x bs tx msg fence first sel Save(YnN after x bs tx msg fence first sel E))|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End Qc4u.

Module Qb4i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaA Qbnm Qbcj QbKi Qa9F QbaY QaOG QU QJB QLb Qp7 QaD QaWM QQ QbW QaG QaR QN Qaq Qar QCw Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

 
Theorem YcAQ {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:
YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yat X q) ->
mapped s ->Ybs s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
YEU s tx floor log kb address lo items hp outer registry count ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YCp=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YyN s hp outer target) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
forall b len x,X b len ->YS b len log YH ->YA b len x ->
memory t x=memory s x.
Proof.
intros RX Away M(prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice)Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(Yb81 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr & Bounds).
set(owns:=fun b len=>YR bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log YH)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(Yaa0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:YyN s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YahZ s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YQX outer active).
assert(Group:YcS s hp owns(outer::(items++rest))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(Yrl _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yv outer<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))]. }
destruct(YcsM s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & _).
intros b len x Part;exact(Keep b len x(or_intror Part)).
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover(Yv r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya6 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YQX r items).
assert(Group:YcS s hp owns(r::(rest++active))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(Yrl _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yv r<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YaqY s hp kb r Al Tr Earlier)as Q.
destruct(YaOA s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
intros b len x Part;exact(Keep b len x(or_intror Part)).
Qed.
End Qb4i.

Module Qc4v.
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
Import list.
Import pan_commonProps.
Import QhC Qcjb Qc4u Qtj Qb4i QbOK Qas QT QU Qan Qp7 Qnl QaD QQ Qsk Qn5 Qai QJ QeR QaR QN Qaq Qar QG QaO QaT QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yk8F input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->YbS y bs tx ->YcL bs target ->
Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->
YZ y bs tx msg fence first X ->(forall q,List.In q L ->Yat X q) ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
forall b len x,X b len ->w2n msg+176<=w2n b ->YA b len x ->memory z x=memory y x.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target /\YeJ y bs target).
{ destruct Position as[Early|Hi].
- exact(YaCh y bs pl rows n bo arr tx log builder msg fence first target
(Ypw y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(Ylh0 X input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(YcWL head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
destruct(Save X RY)as(RX & Keep).
intros b len x Part High Cell.
pose proof RY as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
rewrite(f_equal(@memory _ _)Frame:memory z=memory fin),<-(Keep b len x Part Part High Cell).
exact(YcAQ en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v X
RX Sep Me We Selected A K T(fun _=>Query)Update b len x Part ltac:(right;lia)Cell).
Qed.

Theorem Yie1 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->YbS y bs tx ->Yb4 y bs tx msg fence first target ->
Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->
YZ y bs tx msg fence first X ->(forall q,List.In q L ->Yat X q) ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
forall b len x,X b len ->w2n msg+176<=w2n b ->YA b len x ->memory z x=memory y x.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
destruct(Yief X input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(Yajc en bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer
(Yb2 y en bs tx msg fence first target(fun O H=>proj1(Save O H))Position)ltac:(cbn[tx_rows List.In];tauto)eq_refl
(proj2 Slot)Ptr(proj1 Ro))as Query.
destruct(Save X RY)as(RX & Keep).
intros b len x Part High Cell.
pose proof RY as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
rewrite(f_equal(@memory _ _)Frame:memory z=memory fin),<-(Keep b len x Part Part High Cell).
exact(YcAQ en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v X
RX Sep Me We Selected A K T(fun _=>(or_intror(or_introl(or_intror Query))))Update b len x Part ltac:(right;lia)Cell).
Qed.
End Qc4v.

Module Qc4w.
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
Import QJf QjB Qa24 QK8 Qtj Q84 QbeH QbeG Qpa QCE Q8u QcvC QbOR QcKj Qas QT QU Qan Qp7 QaD Qlj QQ Qa6 Qab Qai QXN QfO QJ Qcn Qac Qaa QN Qar QG Qaz QaUy Qby QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YjWv {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygi c bs addr ->
(forall before last,reached original c Yck before ->Ya before(strlit "addr")addr ->
YbB before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Yck,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->Ykz before last bs tx msg fence first sel) ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->Ykz c t bs tx msg fence first sel.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y).
{ intros x y Eq(Gx & Rx);split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YYe original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(YnN c t bs tx msg fence first sel Frame).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(YaJM head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(Yhx c mark bs addr Entry Key)Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(YhT c mark t bs tx msg fence first sel(YnN c mark bs tx msg fence first sel Entry)).
apply(YhT mark marked t bs tx msg fence first sel
(YgND sel head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(Yhx c mark bs addr Entry Key)Gk Rk K Write)).
apply(YhT marked before t bs tx msg fence first sel(YnN marked before bs tx msg fence first sel Next)).
refine(YhT before done_ t bs tx msg fence first sel _(YnN done_ t bs tx msg fence first sel Exit)).
pose proof(Y0b mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(YcD c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(Yhx c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcD marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YjWt sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Ygi c bs addr ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items item ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yat sel item ->Ykz c t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Apart.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YjWv sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
intros X RX;split.
2:{ intros b len x Own I High Cell.
exact(YhqY input ctxt s0 k sys before last bs pl tx msg fence first ws item lower v sel X D Sys Visit U P Sponge PL Order Work(proj1 Cb)Apart RX Read End b len x I Own High Cell). }
refine(YcbZ input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End X RX).
- destruct KeyOrd;lia.
- apply(YFb input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Y9i before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qc4w.

Module Qc4x.
Import QaQ5.
Import Qcs Qdj Qar QaLN.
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
Import list.
Import QJf QjB QcKk Qh0 Qan5 Qc4w QvN QK8 Qtj Q84 QbzJ Qbgn QbGP Qpa Q8L Qatz QaBW QaYO Qcix QCE Q8u Qiw Qas QY QT QU Qan Qp7 Qap QaD QdN QQ Qa6 Qab Qai Qao QJ Qcn Qac Qaa QaR QN Qar Qa3 QG Qaz Qby Qad QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YloB sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yat(YH5 pl)cache ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(Yat sel cache ->Ykz x t bs tx msg fence first sel).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YasT head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YTV h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 M)At)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(Ybjf input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yhx x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- intros Apart.
apply(YhT x c t bs tx msg fence first sel(YnN x c bs tx msg fence first sel eq_refl)).
exact(YjWt sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yhx x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time Apart).
Qed.
Theorem Yhda sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
Ygi x bs target ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
YZ h bs tx msg fence first sel ->Yat sel cache ->
(G t /\R t) /\Ykz x t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Own Away.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YLI h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YasT head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b Yof read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YTV h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YKU u target read_args op ol ort(YcV _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0 & _ & _ & _ & _ & _ & Lim0 & BT0 & TF0 & FM0 & MF0 & FH0 & _).
pose proof(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(Ybjf input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low
(Yhx u e bs target eq_refl(Keys target Key))
(YcD u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcK u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Gz & Rz).
pose proof(YgX h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YbNd input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(Yhx u e bs target eq_refl(Keys target Key))
(YcD u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcK u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & First).
pose proof(Yhx x z bs target(eq_sym Close)Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YaAz x target args p ls rt(YcV _ _ _ _(proj1 M)At)Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split.
{ exact(Yb7T input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(Yhx z c bs target Close Kz)
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YzO pl bs msg next ltac:(lia)ltac:(lia)LocZ)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time). }
{
destruct Own as(base & _ & _ & _ & Hbase & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FitX).
assert(Apart:Yat sel next).
{ refine(First base _ sel Away FitX).
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold Yo in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(Ycbx h u0 base(proj1 M)Hbase Bound(Yn _ _ _ _ _ _ Original Path))as(top & Pt & Growth & _).
exists top;auto.
}
apply(YhT x c t bs tx msg fence first sel(YnN x c bs tx msg fence first sel eq_refl)).
exact(YgNb sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(Yhx z c bs target Close Kz)
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time Apart). }
Qed.
End Qc4x.

Module Qc4y.
Import QaQ5.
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
Import list.
Import pan_commonProps.
Import QjB QaLP QhC Qh0 Qan5 QbOW QaAn QK8 Qtj QaJW QblN QaCo Q84 QbzK Qbgn Qb9 Qpa Qa63 QbYe Qbez Q8L Qatz QaBX QaFS QaCn QCE Q8u QcKi QcuS Qc4x QcI4 Qas QY QT QsA Qce Qt5 Qan Qp7 Qap Qij Qnl QaD QaV QBT QdN QQ Qa6 Qab Qai Qao QJ Qcn Qaa QaR QN Qaq Qar Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem Yln2 sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
(Yb4 h bs tx msg fence first target \/YcL bs target) ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->

YZ h bs tx msg fence first sel ->Yat sel cache ->
sel base len ->w2n msg+176<=w2n base ->YA base len loc ->
G h ->R h items ->
let Live:=fun u=>G u /\YnO origin u bs tx msg /\memory u loc=memory h loc /\YYk h u bs pl rows n bo arr tx log builder msg fence first in
YnO origin h bs tx msg ->
(forall site args x p ls rt v z,lreach opcode h site x ->YJ site(strlit "set_storage")args ->
Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->memory t loc=memory h loc.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Part High CellX Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _).
pose proof(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
pose proof Own as(top0 & _ & _ & _ & _ & _ & Hi0 & _ & TF0 & FM0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds base len Part)as(_ & _ & End0).
destruct CellX as[Lx Hx].
change(w2n top0<=scratchStart)in Hi0.
assert(Done:Live t);[|exact(proj1(proj2(proj2 Done)))].
refine(Yapj h t ev Live r lower M Ev Fr _ _(conj Gh(conj Ih(conj eq_refl(fun _ _ RX=>RX))))Run Good Time).
- intros x y Mx Op(Gx & Ix & Mem & Pre).
pose proof(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
assert(My:memory y loc=memory h loc)by(rewrite(proj2(proj2(proj2 Op))loc ltac:(lia));exact Mem).
refine(conj Gy(conj _(conj My(YcvC h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op Pre)))).
destruct Op as(_ & Dm & B & W).
pose proof(RM x Gx)as(hp & _ & _ & _ & H & _ & Lim & _).
refine(Y34 origin x y bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM y Gy)
(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x y hp(RM x Gx)(RM y Gy)H Dm B _))Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here(Gx & Ix & Mem & Pre)En Body Bound.
cbn[YTW List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
destruct(YIG h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx(conj Gl(conj Dom(conj Byte _)))Gx).
intros ptr H;change scratchStart with(w2n Yy)in H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- exact(Ydt9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia)Before ltac:(lia)O BA Low Gl Dom Byte W).
- exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL(proj1 Order)Gap ltac:(lia)O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(Y34 origin x z bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM z Gz)_ Dom Ix).
pose proof(RM x Gx)as(top & _ & _ & _ & H & _ & Cap & _).
destruct Eff as[S|[W|W]].
- refine(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- refine(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros;apply W;right;lia.
- exact(YbNa x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
split.
{ rewrite <-Mem;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(Yuj ev loc Fr Bad)as LL;change(scratchStart<=w2n loc)in LL;lia.
- apply W;right;lia.
- apply W;right;lia. }
refine(YbL1 h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(YcAj head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_ & Rx).
destruct(proj2(YaQL head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
set(e:=set_locals ls(dec_clock x))in *.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(YdUe origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
Mx Fr Ex(All site x At) (Yh5 x e fl ev c d eq_refl Car)ML Order(RM e Ge)
(proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix)Body). }
pose proof(Yfbq sel head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yh5 x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low Ge
(YcK x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body)as Wp.
assert(Next:Ykz x z bs tx msg fence first sel)
by exact(YhT x e z bs tx msg fence first sel(YnN x e bs tx msg fence first sel eq_refl)Wp).
split.
{ rewrite <-Mem;exact(proj2(Next sel(Pre(RM x Gx)sel Own))base len loc Part Part High(conj Lx Hx)). }
intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+ destruct(Ybw4 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx & Step).
destruct(YloB sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as(_ & Next).
destruct(YfbB origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz & _) & Keep). refine(conj Gz(conj(Keep Ix) (conj _ _))).
* rewrite <-Mem;exact(proj2(Next Away sel(Pre Rx sel Own))base len loc Part Part High(conj Lx Hx)).
* intros _;exact(YeA h x z bs tx msg fence first(Pre Rx)Step).
+ pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:Ygi x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(YkJ x bs tx msg fence first target(Yb2 h x bs tx msg fence first target(Pre(RM x Gx))Created)Index))
as(hq & item & Pq & Sq & Rq & Wq & Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(Yb2W x bs pl rows n bo arr tx log builder msg fence first target(RM x Gx)Index Pos). }
destruct(Yhda sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Own Away)as(_ & Next).
destruct(Yfbw origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz & _) & Iz).
refine(conj Gz(conj Iz(conj _ _))).
* rewrite <-Mem;exact(proj2(Next sel(Pre(RM x Gx)sel Own))base len loc Part Part High(conj Lx Hx)).
* intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+ exact(Write site args x p ls rt v z At Here(conj Gx(conj Ix(conj Mem Pre)))En Body Bound).
Qed.
End Qc4y.

Module Qc4z.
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
Import list.
Import pan_commonProps.
Import QjB QhC QcI5 QbDh QbDi Qh0 QcI3 Qan5 QbOW QaAn Qtj QaCo Q84 Qb9 Qpa Qct9 Qc4v Q8L QaGe QaBG QCE Q8u Qc4y Quw Qiw Qas QY QT Qan Qp7 Qap Qnl QaD QaV QdN QQ Qa6 Qab Qai QJ Qcn QeR Qaa QaG QaR QN Qaq Qar Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YlhL sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
(Yb4 h bs tx msg fence first target \/YcL bs target) ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
YfO h tx ->
YZ h bs tx msg fence first sel ->Yat sel cache ->
(forall q,List.In q items ->Yat sel q) ->lo<=w2n stop ->
sel base len ->w2n msg+176<=w2n base ->YA base len loc ->
G h ->R h items ->
YnO origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->memory t loc=memory h loc.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Own Away Apart Packet Part High CellX Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(Yln2 sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Part High CellX Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here(Gx & Pins & Mem & Pre)En Body Bound.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YTt h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(Ya3m input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_ & Rows & _) & _);exact Rows.
- destruct(YcWM input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_ & Rows & _);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YCn y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(YdD x y bs tx eq_refl Ix)as Iy.
assert(Result:G z /\YnO origin z bs tx msg /\
(Yak z bs pl rows n bo arr tx log builder msg fence first ->Yb1 y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(Ydpm input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy(Yb2 h y bs tx msg fence first target(YeA h x y bs tx msg fence first(Pre(RM x Gx)) (Ya1 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Older Body Bound)as Post.
destruct(YekI origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy
(Yb2 h y bs tx msg fence first target(YeA h x y bs tx msg fence first(Pre(RM x Gx)) (Ya1 x y bs tx msg fence first eq_refl))Position)
(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz Post)).
- destruct(YeGF origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz(YdWD input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz & Iz & Post).
refine(conj Gz(conj Iz(conj _ _))).
{ rewrite <-Mem.
pose proof(Ya1 x y bs tx msg fence first eq_refl sel(Pre(RM x Gx)sel Own))as RY.
destruct Position as[Position|Pos].
- exact(Yie1 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v sel
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy
(Yb2 h y bs tx msg fence first target(YeA h x y bs tx msg fence first(Pre(RM x Gx)) (Ya1 x y bs tx msg fence first eq_refl))Position)
Addr KeyArg RY Apart Kpl Older Above Packet Body Bound base len loc Part High CellX).
- exact(Yk8F input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v sel
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
Addr KeyArg RY Apart Kpl Older Above Packet Body Bound base len loc Part High CellX). }
intro Rt;refine(YeA h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(YeA x y z bs tx msg fence first(Ya1 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End Qc4z.

Module QdCz.
Import Qlj Qcs Qdj.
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
Import QJf QjB QGw QhC QaEI Qh0 QEj QvN Qtj QaCo Qazm Q84 QeD Qb9 Qpa Q8L QCE Q8u Qc4z Quw Qas QY QT Qah QR6 Qfq QQH QaDp QaBA Qan Qp7 QaK QZ Qap QuH Qnl QaD Qhk QacC QdN QQ Qab Qai Qaf Qc1 QJ QaW Qcn Qag Qaa Q6C QaR QN Qaq Qar Qa3 QG Qaz Qby QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem sstore_dispatch_word sel base len watch ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first s ev ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n tx+72<=w2n address ->YfO s tx ->w2n msg+176<=lo ->YI3 s bs tx msg ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
Yba start ws ->w2n pl+64<=w2n ws ->
Yb7 s ws bs ->YjX pl bs msg cache ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
YZ s bs tx msg fence first sel ->Yat sel cache ->
(forall q,List.In q items ->Yat sel q) ->lo<=w2n stop ->
sel base len ->w2n msg+176<=w2n base ->YA base len watch ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
memory t watch=memory s watch.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Work PW Placed Location Prefix Sep Rows Own Away Apart Packet Part High CellX Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as <-.
pose proof Loc as(pm0 & addr0 & P0 & C0 & K0 & L0).
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))
as(cm & target & Ptr & Cell & Safe & Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
pose proof(Ycz s ev rec(proj1 Live))as Lrec.
pose proof Own as(top & _ & _ & _ & _ & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds base len Part)as(_ & _ & Less).
pose proof(proj2 CellX)as EndWord.
change(w2n top<=scratchStart)in Hi.
refine(proj2(YbQb 85(or_introl eq_refl)main sys s t ev rec watch(proj1(proj1 Live))Path Fetch Ms Fr Gap _ _ Run)).
{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];subst watch;rewrite Yq in EndWord by lia;lia. }
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(YjS input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybq h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:YfO h tx)by(exact(proj2(Ygl s h tx msg Eq)Marks)).
assert(Mode:Yb4 h bs tx msg fence first target \/Qnl.YcL bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(Yb2 s h bs tx msg fence first target(Ya1 s h bs tx msg fence first Eq)Created). }
rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s).
exact(YlhL sel base len watch s input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF
(fun p u A=>Sk p u(Yac _ _ _ _ A))Safe Ptr Cell
(Yhx s h bs target Eq Account)Ch Sep Mode PW(YnS s h ws bs Eq Placed)Location Hm
(Ya1 s h bs tx msg fence first Eq sel Own)Away Apart Packet Part High CellX
HereG
(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows)
(pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl)))Older Above Eval Good End).
Qed.
End QdCz.

Module QdCA.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QcaM QEj Qtj QbjZ Q4v Qcua Qvg Qc2v Quw Qas QT QR6 QeJ Qan QuV QcK QaK QaE QbQ QaD Qpb Qp1 QQ QbS Qab Qai QJ QeR QeX QjA Qaa QaG QN Qaq QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.

Theorem YloE input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
YdU s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->YfO s tx ->YbS s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yab s ev ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yef s p b len ->
forall x,YA b len x ->memory t x=memory s x) ->
rj_inv s ev rec tail l bs tx msg fence first t /\Yab t ev.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables Heap.
destruct(Yhdd input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf)
as(Obs & Place & Buffer & Hot).
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:YhM s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }

pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _).
split;[|exact Buffer].
refine(Yb7e s t root stack ev rec tail l bs tx msg fence first hp
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))Call N Hp X C _ Heap Place Obs Hot).
intros owns Init;exists owns;split;[|auto].
destruct(proj1 Target ev E)as(pm & addr & Ptr & Cell & [K|K] & Where).
- refine(proj1(YdUS input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL Fr Gap Align L(proj1 Ix)_ Before KeyGap After ltac:(lia)BA ltac:(lia)Older Marks Key Layout Fetch Call)Tables owns Init).
exists pm,addr;auto.
- refine(proj1(YfJm input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L(proj1 Ix)_ Before KeyGap After ltac:(lia)BA ltac:(lia)Older Marks Key Layout Fetch Call)Tables owns Init).
exists pm,addr;auto.
Qed.
End QdCA.

Module QdCB.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma BBCopy QbYx Qcuo Qcuq QaeS QEj QaUz Qax2 Qtj Q84 Q4v QbGT QblB Qave QaH3 Q8u Qvg Quw Qas QT QR6 Qgw QeJ Qan QuV QatP QoU QcK QaK QZ Qcc QaE QaD Qpb QQ QbS Qai QJ QeR QeX QN QG Qaz QnQ QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.

Theorem YloT input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
YdU s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->YfO s tx ->YbS s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YaK s ev rec tail ->
YYQ s tail bs pl rows n bo arr tx log buf address msg fence first lo ->
YdV s t ev rec ->
YYQ t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Chain Old Obs.
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:YhM s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & Slot & Account).
destruct(proj1 Target ev E)as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.

intros p prev I.
destruct(YcAi p prev rec tail I)as(ch & J).
assert(Edge:YwV s ch p)by(exists ev,rec,tail;exact(conj Chain J)).
pose proof(proj2(proj2(proj1(proj1(proj2(proj2 Target))ch p Edge))))as LogP.
assert(Single:Ycn s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns & Rt & All);exists owns;split;[exact Rt|].
intros q r[Eq|Bad];[injection Eq as <- <-;exact(All p prev(or_intror I))|contradiction]. }
pose proof(YaQ8 s bs tx msg fence first p prev[]Single LogP)as RX.
destruct(Ylf _ _ _ _ _ N p prev I)as(AboveP & Fp).
assert(Hi:YoX s t ev).
{ pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros x Xhi;apply Obs;split;[right;exact Xhi|].
intro Ex;subst x;rewrite Yq in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(YZX s t ev p prev Hi Fp AboveP(proj1(proj2(proj1(proj2 X)))p prev I))as Back.
destruct(YjR s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:YJz ev(ev+n2w 112)%w).
{ intros i Im Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in Im;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YJ1 s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Old p prev I))as(L0 & Live0 & Safe).
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:Ygj bs pl bo tx log msg fence items cache).
{ intros base len c width J0 Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J0 as[Y|[Y|[Y|[Y|[Y|[Y|[Y|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }

destruct Position as[K0|K0].
- destruct(YdEP input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target(YcJ s p)items ws cache(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q H=>Safe q(proj2(Both q H)))Off112 ltac:(lia)Lev)
as(_ & RT & advanced & RowsT & Apart).
apply(Y1F t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT).
intros q Hit base len c width Alloc;exact(Apart q Hit base len c width(Back base len Alloc)).
- destruct(Ydpj input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target(YcJ s p)items ws cache(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q H=>Safe q(proj2(Both q H)))Off112 ltac:(lia)Lev)
as(_ & RT & advanced & RowsT & Apart).
apply(Y1F t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT).
intros q Hit base len c width Alloc;exact(Apart q Hit base len c width(Back base len Alloc)).
Qed.
End QdCB.

Module QdCC.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QbYx Q1H QEj Qax2 Qtj Qafz Q4v QblB Q8u Qvg QdCz QdCA QdCB QaRc Quw Qas QT QR6 QeJ Qan QuV QatP QcK QaK Qcc QaE QbQ QaD Qpb Qp1 QQ QbS Qai QJ QeR Qh5 QeX QjA QaG QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.

Theorem YloF input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
YdU s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->YfO s tx ->YbS s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yab s ev ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
YaK s ev rec tail ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yw0 s msg ->
YYQ s tail bs pl rows n bo arr tx log buf address msg fence first lo ->
(rj_inv s ev rec tail l bs tx msg fence first t /\Yab t ev) /\
YYQ t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables Chain((Res & Pack) & Clear & _)Susp OldTail.
assert(Post:rj_inv s ev rec tail l bs tx msg fence first t /\Yab t ev).
2:{ split;[exact Post|].
exact(YloT input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Chain OldTail(proj2(proj2(proj1 Post)))). }
refine(YloE input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables _).
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:YhM s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }

destruct Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
intros p prev I base len Seg watch CellX.
pose proof(YfBo s ev rec tail bs pl tx msg fence first ws cache Chain C(proj1 Prefix)Loc(Clear ev E)Susp p prev I)as Away.
destruct C as(owns & Rt & Protect).
pose proof(Yd4 s bs tx msg fence first owns(Yef s p)
(fun u v H=>proj1(Protect p prev I u v H))Rt)as RX.
assert(Old:packet_live s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
{ destruct I as[Eq|InTail];[injection Eq as <- <-;exact(Pack ev E)|exact(OldTail p prev InTail)]. }
destruct(YJ1 s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Old)as(L0 & Live0 & Safe).
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:Ygj bs pl bo tx log msg fence items cache).
{ intros b0 l0 c width J0 Seg0;apply(Sep0 b0 l0 c width);[|exact Seg0].
destruct J0 as[Y|[Y|[Y|[Y|[Y|[Y|[Y|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }

refine(sstore_dispatch_word(Yef s p)base len watch ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L(proj1 Ix) (proj1 Target ev E)Before KeyGap After O BA Low Older Marks Above
(YPm s bs pl rows n bo arr tx log builder msg fence first Joint)Key Work PW Placed Loc Prefix Sep Rows RX Away _ Packet Seg
(proj2(Protect p prev I base len Seg))CellX Fetch Call).
intros q J u v c width H;exact(Safe q(proj2(Both q J))u v c width(or_introl H)).
Qed.
End QdCC.

Module QdCD.
Import Qlj.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qqx QbYO QdCy QaIM Q1H QiF QhR Qpx Qax2 Qtj QnJ Q4v Qpa Qvg Q8y Qc2s QdCC QaRc QdA Qas QT Qau QR6 Qan QaK Qdi Qa1 Qbj Qca Qak Qaj Qc6 QaD Qpb QbE Qa5 QQ QaQ Qcy Qab Qkv Qai QaH Qor QJ Qaa QN QG Qay Qaz QdZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import Ast.
Import ListNotations.

Lemma YloD input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n pl ->Ya9 start pl ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=Yfk start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbL start x ->source_work YI YU(dec_clock x)=Some j ->
lower<=edge ->edge<clock x ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
Yq7 head edge ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Yek bs tx msg fence first x ->Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
(1<clock x -> Yw0 x msg) ->Yln x ->
FLOOKUP(globals x)Yd2=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(n2w 85)) ->
Head y /\YbL start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Older Above Packet Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch.
pose proof(YjS input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(Prior x Past On Strict)as(_ & _ & Joint).
pose proof(Yn _ _ _ _ _ _ Sys Path)as At.
refine(YiXk input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
assert(Nonzero:clock en<>0).
{ intro Zero;pose proof Call as E.
rewrite evaluate_eqn in E;cbn[Yz evaluate_body extra.OPT_MMAP]in E;rewrite Fetch in E.
change(extra.OPT_MMAP(eval en) [])with(@Some(list(panSem.v 64)) [])in E.
cbn[option.OPTION_BIND]in E.
lazymatch type of E with context[lookup_code ?c ?f ?vs]=>destruct(lookup_code c f vs)as[[? [? ?]]|];[rewrite Zero in E|];discriminate E end. }
change(clock x-1<>0)in Nonzero;specialize(Clear ltac:(lia)).
destruct(YeF x On)as(w & G & Pos & Tick).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Past))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(YlC _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.

pose proof(Yad guestAst _ s0 D)as Base.
assert(FromHead:reached driver head Yz en).
{ refine(YlC _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Ycf head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)as Je.
pose proof(YmY bs tx msg fence first x en eq_refl Targets)as Ready.

assert(HeadU:Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u).
{ refine(Yg9t input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path FromHead TimeSys _ Je SP Nib PL Before After O BA Low Older Above Packet KeyGap Kpl Fetch Call Ge Key ltac:(lia)Ready Len).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))). }
assert(Old:YYQ en tail bs pl rows n bo arr tx log buf address msg fence first lo)
by exact(YalB(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(proj2(proj2 Live)ev rec tail Cs)).
destruct(YloF input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Here TimeSys N(proj1 J) (proj1(proj2 J)) (proj1(YpZ x en Meter eq_refl))Je
SP Nib OriginHead(ex_intro _ driver Path)PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key(proj1(proj2 Ready)) (proj2(proj2(proj1(proj1 Je))))
Older Above Packet Ready Len Buf(proj1(proj1(proj1 HeadU)))
(conj(proj1 Cs)(conj(proj1(proj2 Cs))(Yim(dec_clock x)en ev rec((ev,rec)::tail)eq_refl(proj2(proj2 Cs)))))
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)
(Yccj x en msg eq_refl Clear)Old)as(Post & Rows).
exact(conj Post(conj HeadU(fun _=>Rows))).
Qed.
End QdCD.

Module Qc4A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qqx Q1H QiF Qtj Q4v QdCx Qvg QdCD QcjZ QaRc Qb35 Qcbl QT QR6 Qan Qbj QaD QbE Qa5 QaQ Qcy Qbp Qai QJ QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YfwJ start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n pl ->Ya9 start pl ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Yq7 head cut ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
Yek bs tx msg fence first x /\Yfj x bs pl rows n bo arr tx log buf address msg fence first lo /\
(1<clock x -> Yw0 x msg) /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)Yd2=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
w2n pl+64<=w2n bs ->
YbbS start head cut bs pl rows n bo arr tx log buf address msg fence first lo YbB3 ->
YbbS start head cut bs pl rows n bo arr tx log buf address msg fence first lo Ya1X.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After Older Above Packet Le Prior Credit Snap PL Other.
refine(YhOg start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop
D Eq Sys Path U P Time Floor Nib ltac:(lia)BA ltac:(lia)Gap Before After Le Prior Credit Snap PL _).
intros x y j Pr On Run Next End Meter Sep Bank W Cases.

pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)85)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(Yhdw _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx & Targets & Pack & Clear & kb & Kpl & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in *.
exact(YloD input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop
D U P Sys Path Time Floor Nib O BA Low Gap Before After Older Above Packet Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Qc4A.

Module QcKl.
Import Qan.
Import QdL.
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
Import Qaq Qad QZ Qar QG QQ QJ QU.
Open Scope N_scope.
Import QaR QAh Qa9 Qbm Qbb.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qan.
Import Qar Qa9 Qaq Qad.
Import Qa4 QU QQ QJ.
Import Qbf QaR Qbb Qbm Qcq.
Import Base.
Import words alignment.
Import QU QZ QQ QJ Qaq Qad.
Import Qbf Qa9 Qbb Qbm Qcq Qa4 QaR.

Import QAh.
Import QdL.
Import QbpM QqW.
Import QmF.
Import QaPj Qabe Qdw Qai.
Import Qv9 QaJM QEJ Qcvo Qa5D QbM.
Theorem Yft2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns:word 64->N->Prop):
YZ s bs tx msg fence first owns ->
YEc s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
w2n msg+176<=w2n packet ->owns packet bytes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h,Yo s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
YeL s bs arr ->YeL t bs arr.
Proof.
intros Runtime(hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & _)After Own Dom Byte WriteAll R0.
pose proof Runtime as(h & os & fs & ws & Ptr & Al & Max & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tr & Warm & Gr & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,YhQ bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a[BB|[TT|[Msg| (r & b & size & I & Seg & Cell)]]];apply Write;unfold YA in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Base Wide b size Seg)as(_ & _ & End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold YS in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(Yg8 s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->Yay t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
exact(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0).
Qed.

Theorem Yft3 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
mapped s ->YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
w2n msg+176<=w2n packet ->owns packet bytes ->96<=bytes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
(forall k,List.In k YqA ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(T & C & S)After Own Len D B Keep Keys St.
pose proof T as(h & os & fs & ws & H & _ & _ & Bs & Tx & Fence & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit).
pose proof(Limit packet bytes Own)as(_ & _ & End).
pose proof(w2n_lt h).
assert(Hp:forall p,Yo s p ->Yo t p)by(intros p P;unfold Yo;rewrite Keys by(cbn;tauto);exact P).
split.
- apply(YaxA s t bs tx msg fence first owns packet bytes T Own Len ltac:(lia)ltac:(lia)After ltac:(lia));try assumption;apply Keys;cbn;tauto.
- split.
+ apply(YgyI s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)h h msg fence first owns packet bytes M C H(Hp h H)(N.le_refl _)T Own After ltac:(lia));try assumption;try(apply Keys;cbn;tauto).
intros a _ Apart;apply Keep;intros i I E;subst a;rewrite Yq in Apart by lia;lia.
+ apply(Ycgi s t bs tx buf arr msg fence first owns T S D B Hp St).
intros p P a _ A;apply Keep;intros i I E;subst a.
destruct A as[Early|(b & len & Cell & Away)].
* rewrite Yq in Early by lia;lia.
* specialize(Away packet bytes Own);unfold YS in Away;unfold YA in Cell;rewrite Yq in Cell by lia;lia.
Qed.
End QcKl.

Module QbgF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QjB Qh0 QfR Qn8 Quz QaP2 QbpN Q8L Qas QT Qah QbC Q4N QZ QQ Qa5D QEJ Qaf QJ Qft QaR Qaq Qmd QbJ Qad Qa4.
Open Scope N_scope.

Import lemmas.
Import list.
Import extra.
Import QbO6 QbrJ QbW Qe0 QrX Qar Qac QcH.

Lemma YdVe {F}(s:state 64 F)ws bs pl msg X Y item q:
YgI s ws bs pl msg X item ->YgI s ws bs pl msg Y q ->q=item.
Proof.
intros(_ & _ & (_ & P) & _ & _ & (top & B' & W' & S' & T') & _)
(_ & _ & (_ & Slot) & _ & _ & (stop & B & W & S & T) & _).
refine(Ya6 s stop top q item
(conj B(conj W(conj S(YJM _ _ _ _ _ _ T))))
(conj B'(conj W'(conj S'(YJM _ _ _ _ _ _ T'))))_).
congruence.
Qed.

Definition Ya9b {F}(b:state 64 F)bs pl msg sources :=
forall ws item X,FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->
YgI b ws bs pl msg X item ->
forall p k,Ydz msg item p k ->
forall q l,Ydu sources q l ->YS q l p k.

Lemma YgIh {F}(s t b:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet sources:
Ycal s bs pl rows n bo arr tx log buf msg fence first packet ->
(forall r,List.In r sources ->Yas r=32 ->cache_safe_row s r) ->
88<=w2n pl ->w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
Yl b=Yl t ->Ya9b b bs pl msg sources.
Proof.
intros(ws & item & kb & PW & (Live & _) & Placed & Loc & Gap)Rows Low Bound Fit D Byte Keep Name Frame.
pose proof Live as(h & Ptr & _ & _ & _ & W & Slot & Width & Older & Ready).
assert(Data:YgI s ws bs pl msg(Ydz msg item)item).
{ exact(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj(ex_intro _ h Ready)(conj Loc(fun _ _ J=>J)))))))). }
change(Ya9b(Yl b)bs pl msg sources);rewrite Frame.
change(Ya9b t bs pl msg sources).
intros w q X Key At p k High u l(r & I & Size & Seg).
rewrite Name,W in Key;injection Key as <-.
assert(Next:YgI t ws bs pl msg(Ydz msg item)item).
{ refine(Y82 s t ws bs pl msg _ item Low D Byte _ _ Data).
- intros c len a J C;apply Keep;intros i Lt E;subst a.
pose proof(Gap c len J)as Apart;unfold YA in C;unfold YS in Apart.
rewrite Yq in C by lia;lia.
- intros a _ E;apply Keep;intros i Lt Eq;subst a;rewrite Yq in E by lia;lia. }
pose proof(YdVe t ws bs pl msg _ _ item q Next At)as Eq;subst q.
exact(Rows r I Size ws item Live u l p k Seg(proj1 High)).
Qed.
End QbgF.

Module QbTH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc4 QmA QfB Qaq Qd2 Qpv.
Open Scope N_scope.

 
Definition Yaqz(z y:YzA):YzA :=
fun ad k b len=>Ywc(z ad k)b len /\Ywc(y ad k)b len.

Lemma YfIx(z:word 64->N->Prop)b n m:
Ywc z b n ->m<=n ->Ywc z b m.
Proof. intros(p & l & H & A & B)L;exists p,l;split;[exact H|lia]. Qed.

Lemma Yekm(z:word 64->N->Prop)b n:
z b n ->Ywc z b n.
Proof. intros H;exists b,n;split;[exact H|lia]. Qed.

Lemma YkKt {F}(s:state 64 F)z y ad k off width:
YJv s(z ad k)ad off width ->
YJv s(y ad k)ad off width ->
YJv s(Yaqz z y ad k)ad off width.
Proof.
intros(l & d & n & c & A & W & B & C & D & E & G & H & L & R)
(l' & d' & n' & c' & A' & W' & B' & C' & D' & E' & G' & H' & L' & R').
rewrite A in A';injection A' as <-.
pose proof(proj1 W')as J;rewrite(proj1 W)in J;injection J as <-.
assert(Header:Ywc(Yaqz z y ad k)l 24)
by(apply Yekm;exact(conj L L')).
destruct(N.le_ge_cases c c')as[U|U].
- exists l,d,n,c;do 9(split;[assumption|]).
apply Yekm;split;[exact R|exact(YfIx _ _ _ _ R' (N.mul_le_mono_r _ _ width U))].
- exists l,d,n',c';do 9(split;[assumption|]).
apply Yekm;split;[exact(YfIx _ _ _ _ R(N.mul_le_mono_r _ _ width U))|exact R'].
Qed.

Definition joined_parts(a b:word 64->N->Prop)p k:=a p k \/b p k.
Definition Yayx(r t:word 64->Prop)ad:=r ad /\t ad.

Lemma Yh6U {F}(s:state 64 F)hp a b r t z y:
account_list_catalog s hp a r z ->account_list_catalog s hp b t y ->
account_list_catalog s hp(joined_parts a b)(Yayx r t)(Yaqz z y).
Proof.
intros[L R C D E H] [L' R' C' D' E' H'];constructor.
- intros ad[A B]k;exact(YkKt s z y ad k _ _(L ad A k)(L' ad B k)).
- intros ad[A B];destruct(R ad A)as(p & l & S & U).
exists p,l;split;[now left|exact U].
- intros ad k p n[A B] [(q & l & S & U & V)_].
destruct(C ad k q l A S)as(w & m & T & X & Y);exists w,m;split;[now left|lia].
- intros ad peer k p n[A _] [B _] [(q & l & S & U & V)_].
destruct(D ad peer k q l A B S);unfold YS;lia.
- intros ad peer k j[A _] [B _]N0 p n q m[(u & i & S & X & Y)_] [(v & l & T & U & V)_].
destruct(E ad peer k j A B N0 u i v l S T);unfold YS;lia.
- intros ad k p n[A _] [(q & l & S & U & V)_];pose proof(H ad k q l A S);lia.
Qed.

Lemma Yci0 a b r t z y p n:
Ycr a r z p n \/Ycr b t y p n ->
Ycr(joined_parts a b)(Yayx r t)(Yaqz z y)p n.
Proof.
intros[((q & m & Q & X) & D & E)|((q & m & Q & X) & D & E)].
- split;[exists q,m;split;[now left|exact X]|split].
+ intros ad[A _];exact(D ad A).
+ intros ad k u l[A _] [(v & i & S & U & V)_].
destruct(E ad k v i A S);unfold YS;lia.
- split;[exists q,m;split;[now right|exact X]|split].
+ intros ad[_ A];exact(D ad A).
+ intros ad k u l[_ A] [_(v & i & S & U & V)].
destruct(E ad k v i A S);unfold YS;lia.
Qed.
End QbTH.

Module QbYQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QbTH Qc4 Qx1 Qbwm Qc9 Qds Qe2 QlE Qmx Qco QfL QfJ QBA.
Open Scope N_scope.

Lemma YjqT {F}(s:state 64 F)(hp:word 64)tab k n o pos cap nx k' n' o' pos' cap' nx':
YdP s tab k n o pos 20 24 cap ->
Ydj s tab(n2w 0)nx cap 24 ->w2n o+(cap+1)*8<=w2n hp ->
YdP s tab k' n' o' pos' 20 24 cap' ->
Ydj s tab(n2w 0)nx' cap' 24 ->w2n o'+(cap'+1)*8<=w2n hp ->
k=k' /\n=n' /\o=o' /\cap=cap'.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & K & N0 & _ & O)H B
(_ & _ & _ & _ & _ & _ & _ & K' & N' & _ & O')H' B'.
refine(conj(Ybk9 _ _ _ _ _ K K')(conj(Ybk9 _ _ _ _ _ N0 N')(conj(Ybk9 _ _ _ _ _ O O')_))).
pose proof(w2n_lt hp);apply Yg8C;[lia|lia|].
exact(Ybk9 s tab 80 _ _(H 80 _(or_intror(or_intror(or_introl eq_refl))))
(H' 80 _(or_intror(or_intror(or_introl eq_refl))))).
Qed.

Lemma Yh6T {F}(s:state 64 F)hp tab a b(r t:word 64->Prop):
Ym3 s hp tab 20 24 a(fun _ ad=>r ad) ->
Ym3 s hp tab 20 24 b(fun _ ad=>t ad) ->
Ym3 s hp tab 20 24(joined_parts a b)(fun _ ad=>Yayx r t ad).
Proof.
intros[(k & n & o & h & L & H & R & J & K & N0 & O & B & S)|
((k & n & o & h & pos & nx & S & ((L & H) & U) & D & E & J & K & N0 & O & B) & T)]
[(q & m & w & i & L' & H' & R' & J' & Q & M & W & B' & S')|
((q & m & w & i & pos' & nx' & S' & ((L' & H') & U') & D' & E' & J' & Q & M & W & B') & T')];
destruct(YjqT s hp tab _ _ _ _ _ _ _ _ _ _ _ _ L H B L' H' B')as(Ek & En & Eo & Ec);
subst q m w.
- left;exists k,n,o,h;do 8(split;[assumption|]).
intros u l[A|A];[exact(S u l A)|rewrite Ec;exact(S' u l A)].
- left;exists k,n,o,h;do 8(split;[assumption|]).
intros u l[A|A];[exact(S u l A)|rewrite Ec;exact(S' u l A)].
- left;exists k,n,o,i;do 8(split;[assumption|]).
intros u l[A|A];[rewrite <-Ec;exact(S u l A)|exact(S' u l A)].
- right;split.
+ exists k,n,o,h,pos,nx;split.
* intros u l[A|A];[exact(S u l A)|rewrite Ec;exact(S' u l A)].
* split;[exact(conj(conj L H)U)|];do 6(split;[assumption|]);exact B.
+ destruct T as(ns & next & A & C & Values),T' as(ns' & next' & A' & C' & Values').
pose proof(Ybk9 _ _ _ _ _ A A')as Eq;subst ns'.
pose proof(Ybk9 _ _ _ _ _ C C')as Eq;subst next'.
exists ns,next;split;[exact A|split;[exact C|]].
intros j v Valid Link Value u Agree;split.
* apply(Values j v Valid Link Value u);intros b0 len x P;apply Agree;now left.
* apply(Values' j v Valid Link Value u);intros b0 len x P;apply Agree;now right.
Qed.

Lemma YciZ {F}(s:state 64 F)hp tab a b r t z y:
YcF s hp tab a r z ->YcF s hp tab b t y ->
YcF s hp tab(joined_parts a b)(Yayx r t)(Yaqz z y).
Proof.
intros(H & N0 & L & B & I & C)(_ & _ & _ & B' & I' & C').
refine(conj H(conj N0(conj L(conj _(conj(Yh6T s hp tab a b r t I I')
(Yh6U s hp a b r t z y C C')))))).
intros p n[A|A];[exact(B p n A)|exact(B' p n A)].
Qed.
End QbYQ.

Module QbrW.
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

 
Lemma YbEp {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X
(extra:word 64->N->Prop):
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(Yld X s dir packet) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ ps rs zs=>forall p l,extra p l ->Ycr ps rs zs p l) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun h ps rs zs=>Yld X s dir packet h ps rs zs /\
forall p l,extra p l ->Ycr ps rs zs p l).
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & D & B & Y & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Warm) & (origin & registry & regions & Inv & Ac & Private) & ix & Ix & Size & Rd & Prot) & IX)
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
- split;[split;[exact(Ret _ _ Packet)|]|split;[split|]].
+ destruct Warm as(M & warm & Rows & Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R & P);split;[exact R|intros p len S;exact(Ret _ _(P p len S))].
+ exists origin,registry,regions;split;[exact Inv|split;[exact Ac|]].
intros p len Owned;destruct(Private p len Owned)as(Rec & Cat);split.
* intros ad[R _];exact(Rec ad R).
* intros q m(ad & k & [R _] & (u & i & Z & U & V) & _).
destruct(Cat u i(ex_intro _ ad(ex_intro _ k(conj R Z))));unfold YS;lia.
+ exists ix;split;[exact Ix|split;[exact Size|split;[exact Rd|]]].
intros p l S;exact(Ret _ _(Prot p l S)).
+ intros p l S;apply Both;right;exact(More p l S).
Qed.
End QbrW.

Module QdCE.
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

 
Lemma Yk1s {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64)X sources item len0 segs:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Yj1 b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 segs ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(Yld X s dir packet) ->
YLt s dir buf ->w2n buf+64<=w2n tx ->
(forall p k,Ydz msg item p k ->segs p k) ->
(forall p k,segs p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0) ->
(forall p k,Ydz msg item p k ->forall q l,Ydu sources q l ->YS q l p k) ->
Yc72 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns(Slab & Runtime & _ & Kai)Reg Span Hi Incl Inside Peer.
split.
- intros p k High;split.
+ intros q l[I|(h & ix & Pt & Name & R & S)].
* exact(Peer p k High q l I).
* pose proof(proj2(Span h ix Pt Name R q l S)).
pose proof(proj1(Inside p k(Incl p k High))).
destruct Runtime as(_ & _ & _ & _ & _ & _ & _ & _ & TX & _).
left;lia.
+ intros h ix Pt Name R q l S.
destruct(Kai h ix Pt R Name p k q l(or_introl(Incl p k High))S);[now right|now left].
- split.
+ exact(Yd8 s bs tx msg fence first _ _ Runtime(fun p k H=>or_intror(Incl p k H))).
+ apply(YbEp s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _ Reg).
destruct Slab as(T & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & (Heat & Protect) & IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact IX].
intros p k High;destruct(Inside p k(Incl p k High))as(Low & Upper).
exact(Ybwp _ _ _ _ _ _ _ Protect Low Upper).
Qed.
End QdCE.

Module QOK.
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

Import QbgF QdCE QaP2 Qbuh QbnA Qi4 Qvv.

Definition YUY {F}(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources :=
88<=w2n pl /\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
YgI s ws bs pl msg X item /\
Yc72 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.




Lemma Ykjf {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64)X sources item len0 segs ws seed:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Yj1 b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 segs ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(Yld X s dir packet) ->
YLt s dir buf ->w2n buf+64<=w2n tx ->
(forall p k,Ydz msg item p k ->segs p k) ->
(forall p k,segs p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0) ->
Ya9b b bs pl msg sources ->
88<=w2n pl ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
YgI b ws bs pl msg seed item ->(forall p l,seed p l ->X p l) ->
memaddrs s=memaddrs b ->be s=be b ->Ymn b s tx(YbPn pl bs) ->
YUY s s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Src Reg Span Hi Incl Inside Peer Low W W' Data Ext Dom Byte(_ & Keep).
split;[exact Low|exists ws,item;split;[exact W'|split]].
- pose proof Data as(_ & _ & _ & _ & _ & _ & _ & InX).
refine(Yv1 s ws bs pl msg(Ydz msg item)X item _
(fun p l J _=>Ext p l(InX p l J))).
refine(Ye4R b s ws bs pl msg _ item Low Dom Byte _
(fun a A E=>Keep a(conj A E))(Yv1 b ws bs pl msg seed _ item Data(fun p l J _=>J))).
intros p k a J;exact(proj1(proj2(proj2 Src))p k a(Incl p k J)).
- exact(Yk1s b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item len0 segs
Src Reg Span Hi Incl Inside(Peer ws item seed W Data)).
Qed.
End QOK.

Module Qrh.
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
Import Qc4 QbM Qx1 QiI Qd2 QlH QdJ Qjj Quo QQ Qaq Qar Qad Qa4.
Open Scope N_scope.


 
Definition Ysr {F}(s:state 64 F)hp tab(v:word 64):=
forall ps rs zs,YcF s hp tab ps rs zs ->rs v.

Lemma YJX {F}(s:state 64 F)hp tab parts records zones:
YcF s hp tab parts records zones ->
YcF s hp tab parts(Ysr s hp tab)zones.
Proof.
intros D;pose proof D as(H & N0 & L & B & Index & Lists).
assert(Sub:forall v,Ysr s hp tab v ->records v)by(intros v R;exact(R _ _ _ D)).
refine(conj H(conj N0(conj L(conj B(conj _ _))))).
- destruct Index as[E|(Live & ns & nx & Nodes & Next & Values)];[now left|right;split;[exact Live|]].
exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v Range Tag Val t Agree ps rs zs(_ & _ & _ & _ & Alt & _).
destruct Alt as[(ks & ms & ord & half & _ & Header & _)|(_ & ms & mx & M & X & Entries)].
+ pose proof(proj2(Header 64(n2w 1) (or_intror(or_introl eq_refl))))as One.
rewrite(proj2 Next)in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
+ pose proof(proj2 M)as N;rewrite(proj2 Nodes)in N;injection N as <-.
pose proof(proj2 X)as P;rewrite(proj2 Next)in P;injection P as <-.
exact(Entries i v Range Tag Val s(fun _ _ _ _ _=>eq_refl)).

- destruct Lists as[A C D0 E G I];constructor.
+ intros v R;exact(A v(Sub v R)).
+ intros v R;exact(C v(Sub v R)).
+ intros v k b len R;exact(D0 v k b len(Sub v R)).
+ intros v q k b len R Q;exact(E v q k b len(Sub v R)(Sub q Q)).
+ intros v q k j R Q;exact(G v q k j(Sub v R)(Sub q Q)).
+ intros v k b len R;exact(I v k b len(Sub v R)).
Qed.

Lemma YFP {F}(s:state 64 F)hp tab a b t z y p n:
YcF s hp tab b t y ->
Yea s hp tab a(Ysr s hp tab)z p n ->
Yea s hp tab b t y p n.
Proof.
intros D[Piece|[(R & E)|(ad & k & R & Slot & E)]].
- exact(YvN s s hp hp tab b a t y D
ltac:(intros;reflexivity)p n(or_introl Piece)).
- right;left;exact(conj(R _ _ _ D)E).
- right;right;exists ad,k;exact(conj(R _ _ _ D)(conj Slot E)).
Qed.
End Qrh.

Module Qva.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qjj QdJ Qc4 Qar Qaq Qa4 QbM QbW Qcb.

Import QmA Qxe QfB QY QZ Qae.
Open Scope N_scope.

 
Definition Yax0 {F}(s:state 64 F)(records:word 64->Prop)(region:word 64->N->Prop):=
forall ad,records ad ->forall k,YJv s region ad(Yvm k)(Ywv k).

Lemma Yc5Y {F}(s t:state 64 F)hp tab parts records zones area:
Yax0 s records area ->
(forall b len,Yea s hp tab parts records zones b len ->
forall a,YA b len a ->memory t a=memory s a) ->
Yax0 t records area.
Proof.
intros Lists Same;intros ad A k;destruct(Lists ad A k)as(l & d & n & cap & Slot & Words & Used & Cap & Width & Order & Before & Span & Head & Buf).
assert(Field:Yj t ad(Yvm k)=Word l).
{ unfold Yj;rewrite(Same ad 40(or_intror(or_introl(conj A eq_refl))));[exact Slot|unfold YA].
assert(O:Yvm k<=32)by(destruct k;cbn;lia);rewrite Yq by(pose proof(w2n_lt l);lia);lia. }
assert(Header:forall off,off<=16 ->Yj t l off=Yj s l off).
{ intros off O;unfold Yj;apply(Same l 24);[right;right;exists ad,k;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt d);lia);lia]. }
exists l,d,n,cap;split;[exact Field|split;[unfold YfF;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
Qed.


 
Definition Ybco {F}(s:state 64 F)hp directory segments records zones(region:word 64->N->Prop) :=
(forall b len,Yea s hp directory segments records zones b len ->region b len) /\
(forall item,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv item)) ->
Yay s hp item ->forall b len,YV item b len ->region b len) /\Yax0 s records region.

Lemma Yaqr {F}(s t:state 64 F)hp top directory segments more records zones region index:
YcF s hp directory segments records zones ->
Ybco s hp directory segments records zones region ->
(forall b len,Yea s hp directory segments records zones b len ->
forall a,YA b len a ->memory t a=memory s a) ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
Yay s hp index ->Yay t top index ->
Ybco t top directory more records zones region.
Proof.
intros Dir(Directory & Index & Lists)Keep Global Same Old New;split.
- intros b len Piece;apply Directory.
exact(YvN s t hp top directory segments more records zones Dir Keep b len Piece).
- split;[|exact(Yc5Y s t hp directory segments records zones region Lists Keep)].
intros item Name Ready b len Piece.
assert(At:Yv item=Yv index).
{ rewrite Same,Global in Name;now injection Name. }
pose proof(Ya6 t top top item index
(YaO t top item Ready)(YaO t top index New)At)as ->.
exact(Index index Global Old b len Piece).
Qed.

Import QlH Qem QeU QdU Qc4 QhA Qas Qad Qac QjG QWZ.

Definition YnB {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
YcF s hp directory segments records zones /\
Yla s hp bs pl rows n bo arr tx log builder segments records zones /\
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones /\
Yvr directory records zones floor /\floor<=w2n hp /\
YPY segments records zones bs tx buf cell /\
Ybco s hp directory segments records zones region.

Lemma YhpU {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:
YnB s bs pl rows n bo arr tx log buf cell directory floor region ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & _).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.

Lemma YVm {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:
Yl t=Yl s ->
YnB s bs pl rows n bo arr tx log buf cell directory floor region ->
YnB t bs pl rows n bo arr tx log buf cell directory floor region.
Proof.
intros Same(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
exists hp,segments,records,zones;split.
- exact(Yty s t hp directory segments records zones Same Dir).
- split.
+ change(Yla(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+ split.
* exact(Yalj s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Same Ix).
* split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(Ybco(Yl t)hp directory segments records zones region).
now rewrite Same.
Qed.
End Qva.

Module Q7c.
Import QjG.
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
Import Qc4 QbM Qx1 QiI Qd2 QlH QdJ Qjj Quo QQ Qaq Qar Qad Qa4.
Import Qrh Qva Qac.
Open Scope N_scope.

 
Definition YdSd {F}(s:state 64 F)tab area:=
exists hp ps rs zs,YcF s hp tab ps rs zs /\Yax0 s rs area.

Definition Y2Q {F}(s t:state 64 F)tab:=
forall area,YdSd s tab area ->YdSd t tab area.

Lemma YbVy {F}(s t:state 64 F)tab:
Yl t=Yl s ->Y2Q s t tab.
Proof.
intros E area(hp & ps & rs & zs & Dir & R).
exists hp,ps,rs,zs;split;[exact(Yty s t hp tab ps rs zs E Dir)|].
change(Yax0(Yl t)rs area);now rewrite E.
Qed.

Lemma Yamk {F}(s t:state 64 F)hp top tab ps rs zs:
YcF s hp tab ps rs zs ->
mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall p n,Yea s hp tab ps rs zs p n ->
forall x,YA p n x ->memory t x=memory s x) ->
Y2Q s t tab.
Proof.
intros Dir M Dom Byte Ptr Grow Name Same area(h & a & r & z & D & Lists).
pose proof(proj1 D)as H;unfold Yo in H;rewrite(proj1 Dir)in H;injection H as <-.
set(required:=Ysr s hp tab).
assert(Keep:forall p n,Yea s hp tab ps required zs p n ->
forall x,YA p n x ->memory t x=memory s x).
{ intros p n P;exact(Same p n(YFP s hp tab ps ps rs zs zs p n Dir P)). }
exists top,ps,required,zs;split.
- exact(YoN s t hp top tab ps ps required zs
(YJX s hp tab ps rs zs Dir)M Dom Byte Ptr Grow(or_introl eq_refl)Name Keep).
- refine(Yc5Y s t hp tab ps required zs area _ Keep).
intros ad A k;exact(Lists ad(A _ _ _ D)k).
Qed.
End Q7c.

Module QcvE.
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
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QFv Qjj QmF Qd2 Qem.
Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.

Import Q7c Qac.
Theorem YjIK {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached QG.entry_call initial union_body s ->
YZ s bs tx msg fence first owns ->YxM s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
Y2Q s t directory.
Proof.
intros regular owns M At(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & DirGap & IndexGap)
Bin Tin Sizes D S Dst Src Run.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/YV index b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybg s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(Ybg s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fresh))(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
destruct(YeJ2 initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Yamk s t hp top directory parts records zones Dir(path_mapped _ _ _ _ M At)
Dom Byte P(proj1 Span) (eq_trans(proj1(proj2 FinalDir))(eq_sym(proj1(proj2 Dir))))
(fun p n J x C=>ReadCells p n x J C)).
Qed.

Theorem YcOx {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped initial ->reached QG.entry_call initial(YLO off)s ->List.In off[24;8;40;16;48] ->
Inv s ->evaluate(YLO off,s)=(None,t) ->Y2Q s t dir.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(YaIu off Off)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[YaC]))by(apply in_or_app;auto).
destruct(Ybg s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(Ybg s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(Yavf s t off bs tx(Yv source)(Yv target)(YN _ _(proj1 M)_ _ At)
Bs Ts DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
pose proof(Y3s s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yj en bs(record_offset br)=Word(Yv target))
by(change(Yj(Yl en)bs(record_offset br)=Word(Yv target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yv source))
by(change(Yj(Yl en)tx(record_offset tr)=Word(Yv source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
intros area R.
apply(YbVy end_ t dir Exit area).
exact(YjIK initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body area
(YbVy s en dir Entry area R)).
Qed.
End QcvE.

Module QbDz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QbTH QbYQ Qc4 QdJ Qjj QiI Quo Qaq QQ Qad.
Open Scope N_scope.

 
Lemma YeiW {F}(s:state 64 F)hp tab a b r t z y p n:
YcF s hp tab b t y ->
Yea s hp tab(joined_parts a b) (Yayx r t) (Yaqz z y)p n ->
Yea s hp tab b t y p n.
Proof.
intros D[Piece|[([_ R] & E)|(ad & k & [_ R] & Slot & E)]].
- exact(YvN s s hp hp tab b(joined_parts a b)t y D
ltac:(intros;reflexivity)p n(or_introl Piece)).
- right;left;exact(conj R E).
- right;right;exists ad,k;auto.
Qed.

Definition Yb4K {F}(s:state 64 F)tab limit:=
exists hp parts records zones,YcF s hp tab parts records zones /\
forall p n,Yea s hp tab parts records zones p n ->w2n p+n<=limit.

Lemma YjQx {F}(s:state 64 F)hp tab parts records zones:
YcF s hp tab parts records zones ->Yb4K s tab(w2n hp).
Proof.
intro Dir;exists hp,parts,records,zones;split;[exact Dir|].
intros p n P;exact(proj2(proj2(YmL s hp tab parts records zones Dir p n P))).
Qed.

Lemma YjQw {F}(s t:state 64 F)hp top tab limit:
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YA p n x ->memory t x=memory s x) ->
Yb4K s tab limit ->Yb4K t tab limit.
Proof.
intros M H Stop Grow Dom Byte Key Keep(h & a & r & z & D & Low).
assert(h=hp)by(destruct D as(P & _);unfold Yo in H,P;rewrite H in P;now injection P);subst h.
assert(Read:forall p n,Yea s hp tab a r z p n ->
forall x,YA p n x ->memory t x=memory s x).
{ intros p n P x X;destruct(YmL s hp tab a r z D p n P)as(L & N & _).
exact(Keep p n x L N(Low p n P)X). }
exists top,a,r,z;split.
- exact(YoN s t hp top tab a a r z D M Dom Byte Stop Grow(or_introl eq_refl)Key Read).
- intros p n P;exact(Low p n(YvN s t hp top tab a a r z D Read p n P)).
Qed.
End QbDz.

Module QcbL.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh.
Import QbKB QbDz QbTH QbYQ Qd2.
Theorem YjQs {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp packet bytes limit:
Yb4K s dir limit ->mapped s ->Yo s hp ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
exists parts records zones old fresh index,
let members:=old++fresh in
let reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
YcF s hp dir parts records zones /\
(forall p n,Yea s hp dir parts records zones p n ->w2n p+n<=limit) /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\List.Forall2(YaP s tx)tx_rows fresh /\
YcS s hp reg members /\FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) /\Yay s hp index /\
forall(t:state 64 F)top,Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,YdAZ s hp bs tx dir parts records zones members index b len ->YA b len a ->memory t a=memory s a) ->
YxM t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(h2 & b & t0 & y & D2 & Low2)M Ptr Before TxEnd(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & DirAway & IndexAway).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(h2=hp)by(destruct D2 as(A2 & _);unfold Yo in A2;rewrite Ptr in A2;now injection A2);subst h2.
assert(Joined:exists parts records zones,
YcF s hp dir parts records zones /\
(forall p n,Yea s hp dir parts records zones p n ->w2n p+n<=limit) /\
(forall r,List.In r(old++fresh) ->Ytz parts records zones r) /\
Ytz parts records zones index /\Yvr dir records zones floor /\
YPY parts records zones bs tx buf cell /\
(forall p n,Yea s hp dir parts records zones p n ->YS p n packet bytes)).
{ pose proof(Yci0 parts b records t0 zones y)as Both.
assert(Ret:forall p l,Ycr parts records zones p l ->
Ycr(joined_parts parts b)(Yayx records t0)(Yaqz zones y)p l).
{ intros p l P;apply Both;now left. }
exists(joined_parts parts b),(Yayx records t0),(Yaqz zones y).
split;[exact(YciZ s hp dir parts b records t0 zones y Dir D2)|].
split;[intros p n0 P;exact(Low2 p n0(YeiW s hp dir parts b records t0 zones y p n0 D2 P))|].
split;[intros r I p len S;apply Ret;exact(Sep r I p len S)|].
split;[intros p len S;apply Ret;exact(Safe p len S)|].
split.
- destruct Floor as(L & M0 & N0);split;[exact L|split].
+ intros ad[R _];exact(M0 ad R).
+ intros ad k p l[R _] [(q & i & Z & U & V)_];pose proof(N0 ad k q i R Z);lia.
- split.
+ destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
+ intros p n0 P;apply DirAway.
destruct P as[Piece|[([R _] & E)|(ad & k & [R _] & Slot & E)]].
* exact(YvN s s hp hp dir parts(joined_parts parts b)records zones Dir
ltac:(intros;reflexivity)p n0(or_introl Piece)).
* right;left;exact(conj R E).
* right;right;exists ad,k;auto. }
clear Dir D2 Low2 Sep Safe Floor Regions DirAway parts records zones b t0 y.
destruct Joined as(parts & records & zones & Dir & Ceiling & Sep & Safe & Floor & Regions & DirAway).
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
exists parts,records,zones,old,fresh,index;cbn zeta;split;[exact Dir|split;[exact Ceiling|]]. refine((conj B(conj T(conj Group(conj Name(conj Ready _)))))).
intros t top Stop Grow Accounts K Dom Byte Write.
assert(BsRead:forall a,YA bs 80 a ->memory t a=memory s a)by(intros;apply(Write bs 80);[left;auto|assumption]).
assert(TxRead:forall a,YA tx 72 a ->memory t a=memory s a)by(intros;apply(Write tx 72);[right;left;auto|assumption]).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a)
by(intros r I b len a Seg W;apply(Write b len);[right;right;left;exists r;auto|exact W]).
assert(Parts:forall b len,Yea s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a)
by(intros b len Part a W;apply(Write b len);[right;right;right;left;exact Part|exact W]).
assert(Ix:Yay t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Wd;apply(Write b len);[right;right;right;right;exact Seg|exact Wd]. }
pose proof(YoN s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact BsRead]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact TxRead]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(Yki s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply TxRead;unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(YvN s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.
End QcbL.

Module QckB.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QjO Qjj.
Import QAh.
Import QbKB QOr QbrN Qaro QmF Qbf QdL QbC QfG.
Import QbYJ QbDz QcbL.
Theorem YjQy {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src limit:
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
Yb4K s dir limit ->mapped s ->Inv s ->YanW s bs tx dst src ->
exists hp old fresh warm parts records zones ix,
let members:=(old++fresh)++warm in let reads:=YeA3 s hp owns members dir parts records zones ix in
Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\YcF s hp dir parts records zones /\
(forall p n,Yea s hp dir parts records zones p n ->w2n p+n<=limit) /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\List.Forall2(YaP s tx)tx_rows fresh /\
List.Forall2(YaP s msg)message_access_rows warm /\YcS s hp owns members /\
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) /\Yay s hp ix /\
(forall b len,reads b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
forall(t:state 64 F)top,Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b len a,reads b len ->YA b len a ->memory t a=memory s a) ->
(Inv t /\YanW t bs tx dst src) /\forall a,YgB pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv LowDir Map[G C] (Ds & Ss).
pose proof G as(hp & os & fs & ws & H & A & Fit & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
destruct(YyX s bs tx msg fence first hp owns G H)as(old & fresh & warm & B & T & Warm & RG & Runtime).
destruct(YjQs s bs pl rows n bo arr tx log buf cell dir floor hp packet bytes limit LowDir Map H ltac:(lia)ltac:(lia)C)
as(parts & records & zones & os' & fs' & ix & Dir & Low & CB & CT & CG & Name & Ready & Catalog).
assert(O:os'=old).
{ apply(Yg8 s hp hp bs _ _ _ CB B);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fs'=fresh).
{ apply(Yg8 s hp hp tx _ _ _ CT T);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os' fs';exists hp,old,fresh,warm,parts,records,zones,ix;cbn zeta.
refine(conj H(conj A(conj Fit(conj Dir(conj Low(conj B(conj T(conj Warm(conj RG(conj Name(conj Ready(conj _ _)))))))))))).
- intros b len[[Owned|(r & I & Seg)]|[Piece|Ix]].
+ exact(Bounds b len Owned).
+ destruct(proj1(proj1 RG r I))as(Base & Width & Wide & Live);exact(Ycu s hp _ _ _ _ Live Base Wide b len Seg).
+ exact(YmL s hp dir parts records zones Dir b len Piece).
+ destruct Ready as(Base & Width & Wide & Live);exact(YgU _ _ _ _ _ _ Live Base Wide b len Ix).
- intros t top P Al Span Globals Dom Byte Keep.
assert(Out:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Wd;exact(Keep b len a(or_introl(or_introl O))Wd)).
assert(BO:owns bs 80)by(left;left;left;left;auto).
assert(TO:owns tx 72)by(left;left;right;auto).
assert(Next:Inv t).
{ split.
- apply(Runtime t top P Al Span(Globals _ ltac:(cbn;tauto))(Globals(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[B0|[T0|[M0|(r & b & len & I & Seg & Wd)]]].
+ exact(Out bs 80 a BO B0).
+ exact(Out tx 72 a TO T0).
+ apply(Out fence(w2n first-w2n fence)a);[left;right;auto|unfold YA in *;lia].
+ exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj I Seg))))Wd).
- apply(Catalog t top P(proj1 Span)(Globals(strlit "bal_accounts")ltac:(cbn;tauto))(Globals(Yae false)ltac:(cbn;tauto))Dom Byte).
intros b len a[(-> & ->)|[(-> & ->)|[(r & I & Seg)|[Piece|Ix]]]]Wd.
+ exact(Out bs 80 a BO Wd).
+ exact(Out tx 72 a TO Wd).
+ exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj(in_or_app _ _ _(or_introl I))Seg))))Wd).
+ exact(Keep b len a(or_intror(or_introl Piece))Wd).
+ exact(Keep b len a(or_intror(or_intror Ix))Wd). }
split;[split;[exact Next|split;unfold Yj;[rewrite(Out bs 80 _ BO);[exact Ds|]|rewrite(Out tx 72 _ TO);[exact Ss|]];unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
assert(PO:Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(BB:Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl PO))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl BB)))).
intros a Field;apply(YclG s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R Wd;exact(Out b len x(or_introl(or_introl(or_introl R)))Wd).
Qed.
End QckB.

Module QdCF.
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
Import Q8e Qajq QaG QzJ.
Import QUb QcqT QajU.
Section Older.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(dst:table_instance)(rows:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yv src).
Hypothesis Dst:Ya start(strlit "dst")(Yv dst).
Hypothesis Peer:List.In src rows.
Hypothesis Width:Yas src=Yas dst.
Hypothesis Unique:forall q,List.In q rows ->Yv dst<>Yv q.
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.


 
Definition YdIt(s:state 64 F):=
YbC3 start hp owns dst rows s /\
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(Yv dst) ->
YA b len x ->memory s x=memory start x.

Lemma YjQN s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->
YdIt(Yl s) ->YdIt(Yl t).
Proof.
intros At Run(Inv & Same);split.
- exact(YedN initial start hp owns dst rows src M Root Src Dst Peer Width Unique Bounds s t rv At Run Inv).
- destruct Inv as(h & a & H & A & (Low & Hi) & Origin & Strong & Group & Keep).
apply(YWJ(Yl s)s h owns _ eq_refl)in Group.
pose proof(proj1(proj1 Group src(or_intror Peer)))as Ready.
pose proof(YczF s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(Ydnd initial start s(Yv src)(Yv dst)_(proj1 M)Root Src Dst At Rows)
as(key & value & T & K & V & Fit & Query).
intros b len x B L End Cell.
set(r:=Ydt dst a)in *.
change(Yay s h r)in Strong.
pose proof Strong as(Base & _ & Str & Cont).
pose proof(YgU _ _ _ _ _ _ Cont Base Str(Yv r)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & Limit).
change(w2n b+len<=w2n(Yv r))in End.
transitivity(memory s x);[|exact(Same b len x B L End Cell)].
refine(YcUH s t h r key value rv b len Strong
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))H Hi T K V B L ltac:(lia)_ Run x Cell).
intros c n Seg;left;exact(N.le_trans _ _ _ End(YQV s h r Strong c n Seg)).
Qed.

Theorem YlFG t rv:
Yo start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yay start hp dst ->YcS start hp owns(dst::rows) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(Yv dst) ->
YA b len x ->memory t x=memory start x.
Proof.
intros H A Hi Strong G Run.
assert(Seed:YdIt(Yl start)).
{ split;[|intros;reflexivity].
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[left;destruct dst;reflexivity|split;[destruct dst;exact Strong|split;[|intros;reflexivity]]]]]].
destruct dst;exact(YWJ start(Yl start)hp owns _ eq_refl G). }
exact(proj2(YbAB start YdIt(YN _ _(proj1 M)_ _ Root)YjQN t rv Run Seed)).
Qed.
End Older.
End QdCF.

Module QckC.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaD7 Qar Qfv Qdp Qlw QjT Qa4 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import Q8e Qajq QaG QzJ.
Import QtA QJl.
Import Classical.
Import panProps.
Import QdCF.
Theorem Ygby {F}(initial s en fin t:state 64 F)hp owns bs ts arr old o1 dst o2 src rv:
mapped initial ->reached QG.entry_call initial union_body en ->
Yl en=Yl s ->Yl t=Yl fin ->
Ya en(strlit "src")(Yv src) ->Ya en(strlit "dst")(Yv dst) ->
List.In src(old++o1++o2) ->Yas src=Yas dst ->Yay s hp dst ->
Yhn s hp owns bs ts arr old(o1++dst::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(Yv dst) ->
YA b len x ->memory t x=memory s x.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT)Eu.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:Yay en hp dst)by(change(Yay(Yl en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:YcS en hp owns(dst::rows)).
{ apply(YWJ s en hp owns _ Fen);exact(Yaf5 s hp owns _ _ InEq Grp). }
assert(Unique:forall q,List.In q rows ->Yv dst<>Yv q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
intros b len x B L End Cell.
change(memory(Yl t)x=memory(Yl s)x);rewrite Ft,<-Fen.
exact(YlFG initial en hp owns dst rows src M Root Src Dst Peer Width Unique Bounds
fin rv Hen Ah Hi ReadyDst GrpE Eu b len x B L End Cell).
Qed.
End QckC.

Module QbTI.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QjO Qjj.
Import QAh.
Import QbKB QOr QbrN Qaro QmF Qbf QdL QbC QfG.
Import QbDz QcbL.
Import Qah QbYJ QUb QFv QYu QCf.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import QckB QckC QtA Qbng.
Definition YbhI {F}(s:state 64 F)tx msg(owns:word 64->N->Prop)limit:=
(forall b len,owns b len ->w2n b+len<=limit) /\
(forall hp fresh warm,
List.Forall2(YaP s tx)tx_rows fresh ->
List.Forall2(YaP s msg)message_access_rows warm ->
(forall r,List.In r(fresh++warm) ->Ybb s hp r) ->
forall r,List.In r(fresh++warm) ->forall b len,YV r b len ->w2n b+len<=limit) /\
(forall hp ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->forall b len,YV ix b len ->w2n b+len<=limit).

Theorem YjQz {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit
hp regions old o1 dst o2 src rv:
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped initial ->reached QG.entry_call initial body s ->
Ya s(strlit "src")(Yv src) ->Ya s(strlit "dst")(Yv dst) ->
List.In src(old++o1++o2) ->Yas src=Yas dst ->Yay s hp dst ->
Yhn s hp regions bs tx arr old(o1++dst::o2) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
limit<=w2n(Yv dst) ->
YbhI s tx msg owns limit ->Yb4K s dir limit ->
Inv s ->YanW s bs tx bw ow ->
(Inv t /\YanW t bs tx bw ow) /\forall a,YgB pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv M At S D Peer Width Ready Top Run Age(Own & Side & Index)OldDir Live Cells.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YjQy s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit OldDir Ms Live Cells)
as(h & os & fs & ws & parts & records & zones & ix & H & A & Fit & Dir & Low & B & T & W & Group & Name & Ix & Bounds & Restore).
pose proof Top as(Ptr & _ & _ & _ & _ & Bind & _ & _ & G & _).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(os=old).
{ apply(Yg8 s hp hp bs _ _ _ B Bind);intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl I)))). }
subst os.
assert(R:forall r,List.In r(fs++ws) ->Ybb s hp r).
{ intros r I;refine(proj1(proj1 Group r _));rewrite <-List.app_assoc;apply in_or_app;right;exact I. }
pose proof(Ygby initial s s t t hp regions bs tx arr old o1 dst o2 src rv
M At eq_refl eq_refl S D Peer Width Ready Top Run)as Older.
destruct(YcUq initial s s t t hp regions bs tx arr old o1 dst o2 src rv
M At eq_refl eq_refl S D Peer Width Ready Top Run)as(top & a & Grow & (P & Al & Max & _) & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Restore t top P Al(conj Grow Max)_ Dom Byte _).
- intros k InK;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct InK as[<-|[<-|[<-|[<-|[]]]]].
+ exact(YbFK s t rv C Run _(or_introl eq_refl)).
+ exact(YbFK s t rv C Run _(or_intror(or_introl eq_refl))).
+ exact(Yao _ _(proj1 union_preserves_directory_name)(body,s)C(proj2 union_preserves_directory_name)_ _ Run).
+ exact(Yao _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run).
- intros b len x Read Cell.
destruct(Bounds b len Read)as(L & Size & _).
destruct Read as[[O|(r & I & Seg)]|[Piece|Seg]].
+ exact(Older b len x L Size(N.le_trans _ _ _(Own b len O)Age)Cell).
+ rewrite <-List.app_assoc in I;apply in_app_or in I as[I|I].
* exact(Keep b len x(or_intror(ex_intro _ r(conj(in_or_app _ _ _(or_introl I))Seg)))Cell).
* exact(Older b len x L Size(N.le_trans _ _ _(Side hp fs ws T W R r I b len Seg)Age)Cell).
+ exact(Older b len x L Size(N.le_trans _ _ _(Low b len Piece)Age)Cell).
+ exact(Older b len x L Size(N.le_trans _ _ _(Index hp ix Name Ix b len Seg)Age)Cell).
Qed.
End QbTI.

Module QbTJ.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import QaRd QYY QbTI Qa4 Qaq Qar QbM Qad Qbx.
Open Scope N_scope.

Lemma Yd7o {F}(s t:state 64 F)hp top ix:
Yo s hp ->Yo t top ->w2n hp<=w2n top ->
Yay s hp ix ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall b len a,YV ix b len ->YA b len a ->memory t a=memory s a) ->
YKt s t.
Proof.
intros H P Grow Ready Name Dom Byte Key Keep.
refine(YdUm s t hp top ix H Ready Name P _(eq_trans Key Name)).
destruct Ready as(Base & Width & Wide & Live).
exact(conj Base(conj Width(conj Wide(Yfr s t hp top _ _ _(table_lanes ix)_ Live Grow Width eq_refl Dom Byte Keep)))).
Qed.

Lemma Ygtt {F}(s t:state 64 F)tx msg owns limit hp top ix:
Yo s hp ->Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->Yay s hp ix ->
YbhI s tx msg owns limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YA p n x ->memory t x=memory s x) ->
YKt s t.
Proof.
intros H P Grow Name Ready(_ & _ & Index)Dom Byte Key Keep.
refine(Yd7o s t hp top ix H P Grow Ready Name Dom Byte Key _).
intros b n x B;pose proof Ready as(Base & _ & Wide & Live).
destruct(YgU _ _ _ _ _ _ Live Base Wide b n B)as(L & Size & _).
exact(Keep b n x L Size(Index hp ix Name Ready b n B)).
Qed.
End QbTJ.

Module Qc4B.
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
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QFv Qjj QmF Qd2 Qem.
Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.

Import Q7c Qac.
Import QbTJ QYY Qah.
Theorem YjIJ {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached QG.entry_call initial union_body s ->
YZ s bs tx msg fence first owns ->YxM s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
YKt s t.
Proof.
intros regular owns M At(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & DirGap & IndexGap)
Bin Tin Sizes D S Dst Src Run.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/YV index b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybg s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(Ybg s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fresh))(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
destruct(YeJ2 initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Yd7o s t hp top index H P(proj1 Span)IndexReady IndexName Dom Byte
(Yao _ _(proj1 union_preserves_builder_index)(union_body,s)(YN _ _(proj1 M)_ _ At)
(proj2 union_preserves_builder_index)_ _ Run)_).
intros b n0 a Seg Cell;exact(Keep b n0 a(or_introl(or_intror Seg))Cell).
Qed.

Theorem YcOw {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped initial ->reached QG.entry_call initial(YLO off)s ->List.In off[24;8;40;16;48] ->
Inv s ->evaluate(YLO off,s)=(None,t) ->YKt s t.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(YaIu off Off)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[YaC]))by(apply in_or_app;auto).
destruct(Ybg s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(Ybg s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(Yavf s t off bs tx(Yv source)(Yv target)(YN _ _(proj1 M)_ _ At)
Bs Ts DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
pose proof(Y3s s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yj en bs(record_offset br)=Word(Yv target))
by(change(Yj(Yl en)bs(record_offset br)=Word(Yv target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yv source))
by(change(Yj(Yl en)tx(record_offset tr)=Word(Yv source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
refine(YBD s en t(YFa s en Entry)
(YBD en end_ t _(YFa end_ t Exit))).
exact(YjIJ initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body).
Qed.
End Qc4B.

Module Qgp.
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
Import Qc4 QbM Qx1 QiI Qd2 QlH QdJ Qjj QhX QQ Qaq Qar Qad Qa4.
Open Scope N_scope.

 
Lemma Yf7m {F}(s:state 64 F)hp tab parts records more others:
Ym3 s hp tab 20 24 parts(fun _ v=>records v) ->
Ym3 s hp tab 20 24 more(fun _ v=>others v) ->
Ym3 s hp tab 20 24 parts(fun _ v=>records v /\ others v).
Proof.
intros[E|(Live & ns & nx & Nodes & Next & Values)]Alt;[now left|right;split;[exact Live|]].
exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v Range Tag Val t Agree;split;[exact(Values i v Range Tag Val t Agree)|].
destruct Alt as[(ks & ms & ord & half & _ & Header & _)|(_ & ms & mx & M & X & Entries)].
- pose proof(proj2(Header 64(n2w 1) (or_intror(or_introl eq_refl))))as One.
rewrite(proj2 Next)in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
- pose proof(proj2 M)as N;rewrite(proj2 Nodes)in N;injection N as <-.
pose proof(proj2 X)as P;rewrite(proj2 Next)in P;injection P as <-.
exact(Entries i v Range Tag Val s(fun _ _ _ _ _=>eq_refl)).
Qed.

Lemma Ya4X {F}(s:state 64 F)hp tab parts records zones more others zs:
YcF s hp tab parts records zones ->
YcF s hp tab more others zs ->
YcF s hp tab parts(fun v=>records v /\others v)zones.
Proof.
intros(H & N & L & B & Index & Lists)(_ & _ & _ & _ & Alt & _).
refine(conj H(conj N(conj L(conj B(conj(Yf7m s hp tab parts records more others Index Alt)_))))).
destruct Lists as[A C D E G I];constructor.
- intros v[R _];exact(A v R).
- intros v[R _];exact(C v R).
- intros v k b len[R _];exact(D v k b len R).
- intros v q k b len[R _][Q _];exact(E v q k b len R Q).
- intros v q k j[R _][Q _];exact(G v q k j R Q).
- intros v k b len[R _];exact(I v k b len R).
Qed.

Lemma YcTw parts records(others:word 64->Prop)zones b len:
Ycr parts records zones b len ->
Ycr parts(fun v=>records v /\others v)zones b len.
Proof.
intros(C & A & B);split;[exact C|split].
- intros ad[P _];exact(A ad P).
- intros ad k q n[P _];exact(B ad k q n P).
Qed.

Definition Yx0 {F}(s:state 64 F)dir ceiling:=
exists hp parts records zones,YcF s hp dir parts records zones /\
Y2S s hp dir parts records zones ceiling.

Theorem YbH0 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes lo ceiling:
YlH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
Yx0 s dir lo ->lo<=ceiling ->
YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>Ycr parts records zones packet bytes /\
Y2S s hp dir parts records zones ceiling).
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IX)
(top & more & others & zs & Alt & Pieces & Idx)Le.
assert(E:top=hp)by(pose proof(proj1 Alt)as A;unfold Yo in A,H;rewrite H in A;now injection A).
subst top.
pose proof(YcTw parts records others zones)as Shrink.
exists hp,parts,(fun v=>records v /\others v),zones,old,fresh,index.
split;[exact H|split;[exact(Ya4X s hp dir parts records zones more others zs Dir Alt)|]].
split;[exact B|split;[exact T|split;[exact Group|split;[exact Strong|split]]]].
- intros r I b len P;exact(Shrink b len(Sep r I b len P)).
- split;[exact Name|split;[exact Width|split;[exact Start|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split]]]]]].
+ intros b len P;exact(Shrink b len(Safe b len P)).
+ split.
* destruct Floor as(L & R & Z);split;[exact L|split].
-- intros ad[A _];exact(R ad A).
-- intros ad k b len[A _];exact(Z ad k b len A).
* split;[exact Bound|split].
-- destruct Regions as(C & D & E & G & I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ D)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
-- split;[split;[exact(Shrink _ _ Packet)|split]|exact IX].
++ intros b len P;apply N.le_trans with lo;[apply Pieces|exact Le].
apply(YvN s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] & L)|(ad & k & [_ A] & V & L)]].
** now left.
** right;left;auto.
** right;right;exists ad,k;auto.
++ intros r A R b len P;exact(N.le_trans _ _ _(Idx r A R b len P)Le).
Qed.

 
Definition YpX {F}(s:state 64 F)dir ceiling parts records zones index:=
exists hp,YcF s hp dir parts records zones /\
Y2S s hp dir parts records zones ceiling /\
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) /\
Yay s hp index.

Lemma Yarv {F}(s:state 64 F)dir ceiling parts records zones index:
YpX s dir ceiling parts records zones index -> Yx0 s dir ceiling.
Proof.
intros(hp & D & B & _);exists hp,parts,records,zones;auto.
Qed.

Lemma YM6 {F}(s t:state 64 F)dir ceiling parts records zones index hp top:
YpX s dir ceiling parts records zones index ->mapped s ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall b len,Yea s hp dir parts records zones b len \/YV index b len ->
forall a,YA b len a ->memory t a=memory s a) ->
YpX t dir ceiling parts records zones index.
Proof.
intros(h & Dir & Reads & Name & Ready)M H Pt Grow Dom Byte Ac Id Keep.
pose proof(proj1 Dir)as A;unfold Yo in A,H;rewrite H in A;injection A as <-.
assert(New:Yay t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len(or_intror Seg)a Inside). }
exists top;split.
- refine(YoN s t hp top dir parts parts records zones Dir M Dom Byte Pt Grow(or_introl eq_refl)Ac _).
intros b len P;exact(Keep b len(or_introl P)).
- split;[|rewrite Id;auto].
refine(Yacm s t hp top dir parts parts records zones ceiling index Dir Reads _ Name Id Ready New).
intros b len P;exact(Keep b len(or_introl P)).
Qed.
End Qgp.

Module Qlq.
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
Import Qc4 QbM Qx1 QiI Qd2 QlH QdJ Qjj QhX QQ Qaq Qar Qad Qa4.
Import Qgp Qsw Qem Qb7 QjX QdD Qc1 QJ Qaf QG Qab Qai Qaa Qah QhW QbX Qas QZ Qac QN QT Qae.
Import Qva.
Import QmA Qxe.
Open Scope N_scope.

Definition YdE {F}(s:state 64 F)dir area:=
exists hp ps rs zs,YcF s hp dir ps rs zs /\Ybco s hp dir ps rs zs area.

Definition YhR {F}(s:state 64 F)(plan:word 64->word 64->N->Prop):=
forall hp dir,Yo s hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->
YdE s dir(plan hp).

Definition YOb(hp b:word 64)len:=w2n b+len<=w2n hp.

Lemma YcoI {F}(s:state 64 F)bo arr pl rows n bs cell:
YbO s bo arr pl rows n bs cell ->YhR s YOb.
Proof.
intros(_ & _ & _ & h & tab & ps & rs & zs & buf & lo & D & _)hp dir H Name.
destruct D as(P & N & Rest);unfold Yo in H,P;rewrite H in P;injection P as <-.
rewrite Name in N;injection N as <-.
exists hp,ps,rs,zs;split;[exact(conj H(conj Name Rest))|].
destruct(Yafo s hp dir ps rs zs(w2n hp)(conj H(conj Name Rest))(N.le_refl _))as(B & I).
refine(conj B(conj I _)).
destruct Rest as(_ & _ & _ & [Lists _ _ _ _ Limit]).
intros ad A k;exact(YCT s(zs ad k) (YOb hp)ad _ _
(fun p n Z=>Limit ad k p n A Z) (Lists ad A k)).
Qed.
Local Opaque evaluate Yi guestAst.

Lemma history_scan_region {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor area:
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
YdE s dir area ->
YnB s bs pl rows n bo arr tx log buf cell dir floor area.
Proof.
intros(hp & parts & records & zones & Dir & (old & fresh & B & T & Group & Sep) & Ix & Floor & Bound & Regions)
(top & more & others & zs & Alt & Pieces & Idx & Lists).
assert(E:top=hp)by(pose proof(proj1 Alt)as A;unfold Yo in A;rewrite(proj1 Dir)in A;now injection A).
subst top.
pose proof(YcTw parts records others zones)as Shrink.
exists hp,parts,(fun v=>records v /\others v),zones.
split;[exact(Ya4X s hp dir parts records zones more others zs Dir Alt)|].
split.
- exists old,fresh;split;[exact B|split;[exact T|split;[exact Group|]]].
intros r I b len P;exact(Shrink b len(Sep r I b len P)).
- split.
+ intros h xs ys H X Y G.
destruct(Ix h xs ys H X Y G)as(r & Name & Width & Start & Ready & Apart & Scratch & Safe).
exists r;split;[exact Name|split;[exact Width|split;[exact Start|split;[exact Ready|split;[exact Apart|split;[exact Scratch|]]]]]].
intros b len P;exact(Shrink b len(Safe b len P)).
+ split.
* destruct Floor as(L & R & Z);split;[exact L|split].
-- intros ad[A _];exact(R ad A).
-- intros ad k b len[A _];exact(Z ad k b len A).
* split;[exact Bound|split].
-- destruct Regions as(C & D & E & G & I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ D)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
-- split;[|exact(conj Idx(fun ad R k=>Lists ad(proj2 R)k))].
intros b len P;apply Pieces.
apply(YvN s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] & L)|(ad & k & [_ A] & V & L)]].
++ now left.
++ right;left;auto.
++ right;right;exists ad,k;auto.
Qed.


Theorem YbfQ {F}(start s t:state 64 F)lower bs pl rows n bo arr tx log buf cell dir floor plan:
YhR s plan ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
YbO s bo arr pl rows n bs cell ->
YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor ->
YnB t bs pl rows n bo arr tx log buf cell dir floor(plan tx).
Proof.
intros SeedArea M B At U P Time Run(_ & _ & Ix & hp & tab & parts & records & zones & buf0 & lo & Dir & _)
(top & old & fresh & Pt & _ & _ & _ & Room & _ & T & _)Scan.
destruct(YtK start s t lower M B At U P Time Run)
as(base & H & Ts & _ & Dom & Byte & Keep).
rewrite T in Ts;injection Ts as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Keys:forall key,List.In key Yhc ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key In;pose proof checked_fresh_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys key In);apply Bool.andb_true_iff in Keys as(C & K).
exact(Yao _ _ C(Qc1.fresh_tx_call,s)(proj1 Ms)K _ _ Run). }
pose proof(Keys(strlit "bal_accounts")ltac:(unfold Yhc;cbn;tauto))as Ac.
pose proof(Keys(Yae false)ltac:(unfold Yhc;cbn;tauto))as Id.
apply(history_scan_region t bs pl rows n bo arr tx log buf cell dir floor _ Scan).
destruct Scan as(_ & _ & _ & _ & (_ & Name & _) & _).
rewrite Ac,(proj1(proj2 Dir))in Name;injection Name as <-.
destruct Ix as(h & _ & _ & _ & r & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Index & _ & _ & Ready & _).
pose proof(proj1 Dir)as A;unfold Yo in A,Ptr;rewrite H in A,Ptr;injection A as <-;injection Ptr as <-.
destruct(SeedArea tx tab H(proj1(proj2 Dir)))as(h0 & ps & rs & zs & Alt & Within).
pose proof(proj1 Alt)as A0;unfold Yo in A0;rewrite H in A0;injection A0 as <-.
assert(Seed:YpX s tab(w2n tx)ps rs zs r).
{ exists tx;exact(conj Alt(conj(Yafo _ _ _ _ _ _ _ Alt(N.le_refl _))(conj Index Ready))). }
assert(Frame:forall b len,Yea s tx tab ps rs zs b len \/YV r b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len[Piece|Seg]a Cell;unfold YA in Cell.
- destruct(YmL _ _ _ _ _ _ Alt b len Piece)as(L & _ & End);apply Keep;lia.
- destruct Ready as(L & _ & Wide & Content).
destruct(YgU _ _ _ _ _ _ Content L Wide b len Seg)as(Lb & _ & End);apply Keep;lia. }
destruct(YM6 s t tab _ ps rs zs r tx top Seed Ms H Pt ltac:(lia)Dom Byte Ac Id Frame)
as(final & Done & _ & _ & New).
exists final,ps,rs,zs;split;[exact Done|].
exact(Yaqr s t tx final tab ps ps rs zs _ r Alt Within
(fun b len J=>Frame b len(or_introl J))Index Id Ready New).
Qed.
End Qlq.

Module Qb4j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QbTH QbYQ Qc4 QdJ Qjj QiI Quo Qaq QQ Qad.
Open Scope N_scope.

 
Import QbDz Q7c Qac.

Definition YccP {F}(origin s:state 64 F)tab limit:=
Yb4K s tab limit /\Y2Q origin s tab.

Lemma Yhiy {F}(s t:state 64 F)hp tab parts records zones:
Yl t=Yl s ->YcF t hp tab parts records zones ->
YccP s t tab(w2n hp).
Proof.
intros Same Dir;exact(conj(YjQx _ _ _ _ _ _ Dir)(YbVy s t tab Same)).
Qed.

Lemma YdcU {F}(origin s t:state 64 F)hp top tab limit:
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YA p n x ->memory t x=memory s x) ->
YccP origin s tab limit ->YccP origin t tab limit.
Proof.
intros M H Stop Grow Dom Byte Key Keep(Old & Carry).
split;[exact(YjQw s t hp top tab limit M H Stop Grow Dom Byte Key Keep Old)|].
destruct Old as(h & a & r & z & D & Low).
assert(h=hp)by(destruct D as(P & _);unfold Yo in H,P;rewrite H in P;now injection P);subst h.
assert(Read:forall p n,Yea s hp tab a r z p n ->
forall x,YA p n x ->memory t x=memory s x).
{ intros p n P x X;destruct(YmL s hp tab a r z D p n P)as(L & N & _).
exact(Keep p n x L N(Low p n P)X). }
intros area R;exact(Yamk s t hp top tab a r z D M Dom Byte Stop Grow Key Read area(Carry area R)).
Qed.
End Qb4j.

Module QcbM.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QjO Qjj.
Import QAh.
Import QbKB QOr QbrN Qaro QmF Qbf QdL QbC QfG.
Import QbDz QcbL.
Import Qah QbYJ QUb QFv QYu QCf.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import QckB QckC QtA Qbng.
Import QbTI Qk2 Qcb QbW.
Lemma Ye7Y {F}(s:state 64 F)tx msg(owns:word 64->N->Prop)limit hp fs ws ix:
(forall b len,owns b len ->w2n b+len<=limit) ->
List.Forall2(YaP s tx)tx_rows fs ->
List.Forall2(YaP s msg)message_access_rows ws ->
(forall r,List.In r(fs++ws) ->Ybb s hp r) ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Ybb s hp ix ->
(forall r,List.In r(ix::fs++ws) ->forall b len,YV r b len ->w2n b+len<=limit) ->
YbhI s tx msg owns limit.
Proof.
intros O T W R Name Ready Low;split;[exact O|split].
- intros top f w T' W' R'.
assert(f=fs).
{ apply(Yg8 s top hp tx _ _ _ T' T);intros q I;
[apply R'|apply R];apply in_or_app;now left. }
assert(w=ws).
{ apply(Yg8 s top hp msg _ _ _ W' W);intros q I;
[apply R'|apply R];apply in_or_app;now right. }
subst f w;intros r I;exact(Low r(or_intror I)).
- intros top q N Q;rewrite Name in N;injection N as Eq.
pose proof(Ya6 s hp top ix q Ready(YaO s top q Q)Eq)as E.
subst q;exact(Low ix(or_introl eq_refl)).
Qed.

Lemma Yg67 {F}(s:state 64 F)bs tx msg fence first owns hp ix:
YZ s bs tx msg fence first owns ->Yo s hp ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->Yay s hp ix ->
YbhI s tx msg owns(w2n hp).
Proof.
intros(h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & W & G & _ & Bounds)Ptr Name Ready.
assert(h=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(R:forall r,List.In r(fs++ws) ->Ybb s hp r).
{ intros r I;refine(proj1(proj1 G r _));rewrite <-List.app_assoc;apply in_or_app;right;exact I. }
pose proof(YaO s hp ix Ready)as Ix.
apply(Ye7Y s tx msg owns _ hp fs ws ix(fun b len O=>proj2(proj2(Bounds b len O)))T W R Name Ix).
intros r I b len Seg.
assert(Y:Ybb s hp r)by(destruct I as[<-|I];[exact Ix|exact(R r I)]).
destruct Y as(Base & _ & Wide & Live);exact(proj2(proj2(Ycu s hp _ _ _ _ Live Base Wide b len Seg))).
Qed.

Lemma Yc9E {F}(s t:state 64 F)bs tx msg fence first owns limit hp ix:
YZ s bs tx msg fence first owns ->Yo s hp ->
owns tx 72 ->owns fence(w2n first-w2n fence) ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->Yay s hp ix ->
YbhI s tx msg owns limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YA p n x ->memory t x=memory s x) ->
YbhI t tx msg owns limit.
Proof.
intros(h & os & fs & ws & H & _ & _ & _ & TF & FM & MF & End & _ & _ & _ & T & W & G & _ & Bounds)
Ptr TX FN Name Ready(O & S & Idx)Dom Byte Key Keep.
assert(h=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(R:forall r,List.In r(fs++ws) ->Ybb s hp r).
{ intros r I;refine(proj1(proj1 G r _));rewrite <-List.app_assoc;apply in_or_app;right;exact I. }
assert(Low:forall r,List.In r(ix::fs++ws) ->forall b len,YV r b len ->w2n b+len<=limit).
{ intros r[<-|I];[exact(Idx hp ix Name Ready)|exact(S hp fs ws T W R r I)]. }
assert(Post:forall r,List.In r(ix::fs++ws) ->Ybb t hp r).
{ intros r I;assert(Y:Ybb s hp r)
by(destruct I as[<-|I];[exact(YaO s hp ix Ready)|exact(R r I)]).
destruct Y as(Base & Width & Wide & Live);refine(conj Base(conj Width(conj Wide _))).
apply(Ylh s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b len x Seg Cell;destruct(Ycu s hp _ _ _ _ Live Base Wide b len Seg)as(B & L & _).
exact(Keep b len x B L(Low r I b len Seg)Cell). }
pose proof(w2n_lt hp);destruct(Bounds tx 72 TX)as(B & _).
refine(Ye7Y t tx msg owns limit hp fs ws ix O _ _(fun r I=>Post r(or_intror I))
(eq_trans Key Name)(Post ix(or_introl eq_refl))Low).
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[exact YBv| |exact T].
split;[exact Dom|intros x Cell;exact(Keep tx 72 x B ltac:(lia)(O tx 72 TX)Cell)].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(lia));[| |exact W].
+ intros r[<-|[<-|[]]];cbn;lia.
+ split;[exact Dom|intros x Cell].
pose proof(O _ _ FN);exact(Keep msg 176 x ltac:(lia)ltac:(lia)ltac:(lia)Cell).
Qed.
End QcbM.

Module QcbN.
Import QYY QbTJ QaRd.
Import Qb4j Q7c.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QjO Qjj.
Import QAh.
Import QbKB QOr QbrN Qaro QmF Qbf QdL QbC QfG.
Import QbDz QcbL.
Import Qah QbYJ QUb QFv QYu QCf.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import QckB QckC QtA Qbng.
Import QbTI QcbM Qa4c Qac4 QlE.

Definition YbJ8 {F}(origin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(s:state 64 F):=
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes s /\
YanW s bs tx bw ow /\(YbhI s tx msg owns limit /\YKt origin s) /\YccP origin s dir limit /\
(forall hp,Yo s hp ->limit<=w2n hp) /\
YgQ s bw(n2w 20*n2w 8)%w(fun v=>limit<=w2n v) /\
(forall a,YgB pl bo a ->memory s a=memory origin a).

Theorem YgoF {F}(initial origin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit
(x s t:state 64 F)hp regions old o1 dst o2 src rv:
let More:=YbJ8 origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit in
mapped initial ->reached QG.entry_call initial body s ->Yl s=Yl x ->
Ya s(strlit "src")(Yv src) ->Ya s(strlit "dst")(Yv dst) ->
List.In src(old++o1++o2) ->Yas src=Yas dst ->Yay x hp dst ->
Yhn x hp regions bs tx arr old(o1++dst::o2) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
limit<=w2n(Yv dst) ->More(Yl x) ->More(Yl t).
Proof.
intros More M At Frame S D Peer Width ReadyX TopX Run Age Before.
rewrite <-Frame in Before.
destruct Before as(Live0 & Cells & (Side0 & Orig0) & OldDir0 & Floor & Values & Early).
pose proof(path_mapped _ _ _ _ M At)as MapS.
pose proof TopX as(Hx & _).
assert(Ptr0:Yo s hp)by(change(Yo(Yl s)hp);rewrite Frame;exact Hx).
pose proof(Y3s(Yl s)s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live0)as Live.
pose proof(YdcU origin(Yl s)s hp hp dir limit MapS Ptr0 Ptr0(N.le_refl _)eq_refl eq_refl eq_refl
ltac:(intros;reflexivity)OldDir0)as OldDir.
pose proof Live0 as(G0 & h0 & _ & _ & _ & _ & _ & ix0 & H0 & _ & _ & _ & _ & _ & _ & Name0 & _ & _ & Ix0 & _).
pose proof(Yc9E(Yl s)s bs tx msg fence first _ limit h0 ix0 G0 H0
ltac:(left;left;right;auto)ltac:(left;right;auto)Name0 Ix0 Side0 eq_refl eq_refl eq_refl
ltac:(intros;reflexivity))as Side.
change(YgQ s bw(n2w 20*n2w 8)%w(fun v=>limit<=w2n v))in Values.
pose proof(Yapx x s hp regions bs tx arr old(o1++dst::o2)(eq_sym Frame)TopX)as Top.
assert(Ready:Yay s hp dst).
{ change(Yay(Yl s)hp dst);rewrite Frame;exact ReadyX. }
destruct(YjQz initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit
hp regions old o1 dst o2 src rv M At S D Peer Width Ready Top Run Age Side(proj1 OldDir)Live Cells)as((LiveT & CellsT) & Same).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Top as(Ptr & _).
pose proof(Ygby initial s s t t hp regions bs tx arr old o1 dst o2 src rv
M At eq_refl eq_refl S D Peer Width Ready Top Run)as Older.
assert(Low:forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YA p n x ->memory t x=memory s x).
{ intros p n0 a L N U;exact(Older p n0 a L N(N.le_trans _ _ _ U Age)). }
destruct(YcUq initial s s t t hp regions bs tx arr old o1 dst o2 src rv
M At eq_refl eq_refl S D Peer Width Ready Top Run)as(top & a & Grow & (P & Al & Max & _) & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj1 Ms)as C.
split;[exact(Y3s t(Yl t)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl LiveT)|split;[exact CellsT|split]].
- destruct Live as(G & h & parts & records & zones & os & fs & ix & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ix & _).
split.
2:{ refine(YBD origin(Yl s) (Yl t)Orig0
(YBD(Yl s)s(Yl t) (YFa _ _ eq_refl)_)).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst h.
exact(Ygtt s(Yl t)tx msg _ limit hp top ix Ptr P Grow Name Ix Side Dom Byte
(Yao _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run)Low). }
exact(Yc9E s(Yl t)bs tx msg fence first _ limit h ix G H
ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix Side Dom Byte
(Yao _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run)Low).
- split;[exact(YdcU origin s(Yl t)hp top dir limit Ms Ptr P Grow Dom Byte
(Yao _ _(proj1 union_preserves_directory_name)(body,s)C(proj2 union_preserves_directory_name)_ _ Run)Low OldDir)|].
split;[|split].
+ intros q Q;change(Yo t q)in Q;unfold Yo in Q,P;rewrite P in Q;injection Q as <-;exact(N.le_trans _ _ _(Floor hp Ptr)Grow).
+ destruct(Y2O s hp regions bs tx arr old(o1++dst::o2)bw Top(proj1 Cells))as(rb & I & Addr & Sz & Rb).
rewrite <-Addr in Values|-*.
apply(Y59 s t hp rb _ _ Rb Values Dom).
intros p len y Seg;exact(Keep p len y(or_intror(ex_intro _ rb(conj(in_or_app _ _ _(or_introl I))Seg)))).
+ intros y Y;exact(eq_trans(Same y Y)(Early y Y)).
Qed.
End QcbN.

Module QayU.
Import QYY QbTJ QaRd.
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
Import Qc4 QbM Qx1 QiI Qd2 QlH QdJ Qjj QhX QQ Qaq Qar Qad Qa4.
Import Qgp Qsw Qem Qb7 QjX QdD Qc1 QJ Qaf QG Qab Qai Qaa Qah QhW QbX Qas QZ Qac QN QT Qae.
Import Qva.
Import QmA Qxe.
Open Scope N_scope.

Import Qlq Qrh Q7c QcbN QbTI QbDz Qb4j QbrN QlE QY QaA QbC.

Definition YaYo {F}(s:state 64 F)bs dir(bound:word 64):=
YdE s dir(YOb bound) /\
exists bw,Yj s bs 32=panSem.Word bw /\
YgQ s bw(n2w 20*n2w 8)%w(fun v=>w2n bound<=w2n v).

 
Theorem Ykg9 {F}(origin s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow bound ps rs zs:
YcF origin bound dir ps rs zs ->
YbJ8 origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n bound)s ->
w2n tx+72<=w2n bound /\YaYo s bs dir bound.
Proof.
intros D(_ & (Slot & _) & ((Below & _ & Index) & _) & ((top & parts & records & zones & Alt & Read) & Carry) & _ & Term & _).
split;[apply Below;left;left;right;auto|].
split;[|exists bw;auto].
assert(Seed:YdSd origin dir(YOb bound)).
{ exists bound,ps,rs,zs;split;[exact D|].
destruct D as(_ & _ & _ & _ & _ & [Lists _ _ _ _ Limit]).
intros ad A k;exact(YCT origin(zs ad k) (YOb bound)ad _ _
(fun p n Z=>Limit ad k p n A Z) (Lists ad A k)). }
destruct(Carry _ Seed)as(h & more & others & extra & Later & Live).
assert(h=top)by(pose proof(proj1 Alt)as P;pose proof(proj1 Later)as H;unfold Yo in H,P;rewrite H in P;now injection P).
subst h.
exists top,more,(Ysr s top dir),extra.
split;[exact(YJX _ _ _ _ _ _ Later)|].
split;[intros c l J;exact(Read c l(YFP _ _ _ _ _ _ _ _ _ _ Alt J))|].
split;[exact(Index top)|].
intros ad A;exact(Live ad(A _ _ _ Later)).
Qed.
End QayU.

Module QbYR.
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
Import alignment.
Import QY QT QU QUh QFe QtH Qs5 QQ Q0O Qapc QtA QbD Qaf QJ Qac Qfo QN Qar QG Qac4 QajG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation get_body:=(Yh guestFn_htab_get).


Definition YcsL {F}(initial:state 64 F)owns bs ts arr o b(More:state 64 F->Prop):=
forall u2 v2 r2 flag key src,reached QG.entry_call initial YWQ u2 ->
FLOOKUP(locals u2)(strlit "bouter")=Some b ->
FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->
eval u2 YSy=Some(ValWord(n2w 1)) ->
evaluate(YWQ,u2)=(r2,v2) ->YWf r2 ->
YaEP owns bs ts arr o b key src(Yl u2) ->More(Yl u2) ->More(Yl v2).

Theorem Yi6Y {F}(initial:state 64 F)owns bs ts arr o b(More:state 64 F->Prop) (lower:N):
mapped initial ->YcsL initial owns bs ts arr o b More ->
(forall x bw,More(Yl x) ->b=ValWord bw ->Yj x bs 32=panSem.Word bw ->
Ywi x bw(fun v=>lower<=w2n v)) ->
(forall x en fin h old o1 q o2 qs rv,
reached QG.entry_call initial union_body en ->Yl en=Yl x ->
Ya en(strlit "src")(Yv qs) ->Ya en(strlit "dst")(Yv q) ->
List.In qs(old++o1++o2) ->Yas qs=Yas q ->Yay x h q ->
Yhn x h owns bs ts arr old(o1++q::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
lower<=w2n(Yv q) ->More(Yl x) ->More(Yl fin)) ->
forall u v r flag key src,reached QG.entry_call initial YKE u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(YKE,u)=(r,v) ->YWf r ->
YaEP owns bs ts arr o b key src(Yl u) ->More(Yl u) ->More(Yl v).
Proof.
intros M Miss Floor Hit u v r flag key src R Lo Lb Ls Nf E N Arm Given.
pose proof(YN _ _(proj1 M)_ _ R)as C.
pose proof R as R0;unfold YKE in R0,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock u=?0)eqn:Cl;[injection E as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call u(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]pc ls sh)by(exists vs;auto).
destruct(Ycn0 u pc ls sh C Entry)as(-> & bw' & key' & Lbw & Ek & Lt & Lk).
rewrite fix_clock_evaluate in E.
set(eg:=set_locals ls(dec_clock u))in *.
destruct(evaluate(get_body,eg))as[res g0]eqn:Run.
destruct res as[[| | | |m| |]|];try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
pose proof(continuation_run(strlit "m")(Comb[One;One])_ _ Yaf2 u _ _ _ m g0 Entry Run S1 S2)as Step1.
destruct(YKh m S1)as(f & val & ->).
set(u1:=set_var(strlit "m")(panSem.RStruct[ValWord f;ValWord val])(set_locals(locals u)g0))in *.
destruct(evaluate(Yaf2,u1))as[r1 z]eqn:Cont;injection E as <- <-.
assert(Ru1:reached QG.entry_call initial Yaf2 u1)by exact(reached_child _ _ _ _ _ _ R0 Step1).
assert(Fg:Yl g0=Yl eg)by exact(YAJ eg g0 _ C Run).
set(u2:=set_var(strlit "binner")(ValWord(n2w 0))u1).
assert(Ru2:reached QG.entry_call initial YWQ u2)
by(eapply reached_child;[exact Ru1|exact(dec_run(strlit "binner")One(panLang.Const(n2w 0))YWQ u1(ValWord(n2w 0))eq_refl eq_refl)]).
unfold Yaf2 in Cont;rewrite evaluate_eqn in Cont;cbn[evaluate_body eval]in Cont.
rewrite(proj2(bool_decide_spec _)eq_refl)in Cont.
change(set_locals(locals u1|+(strlit "binner",ValWord(n2w 0)))u1)with u2 in Cont.
change(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm
(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))
(Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]))with YWQ in Cont.
destruct(evaluate(YWQ,u2))as[r2 z2]eqn:Body;injection Cont as <- <-.
change(More(Yl z2)).
assert(Lu2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals u2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold u2,u1;rewrite Yaal by congruence;rewrite Yaal by congruence;reflexivity. }
assert(Mloc:FLOOKUP(locals u2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold u2;rewrite Yaal by discriminate;apply YaA9. }
assert(G:eval u2 YSy=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0))).
{ unfold YSy;cbn[eval];rewrite Mloc;reflexivity. }
destruct(word_cmp Equal f(n2w 0))eqn:Fz.
{  
assert(Back:Yl u=Yl u2)by(change(Yl u=Yl g0);rewrite Fg;reflexivity).
rewrite Back in Given;apply(Miss u2 z2 r2 flag key src Ru2);[rewrite Lu2 by discriminate;exact Lb|rewrite Lu2 by discriminate;exact Ls|exact G|exact Body|exact N| |exact Given].
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & Rest);exists x0,h,old,others,Src,bw,ow;split;[|exact Rest].
rewrite Fx;change(Yl u=Yl g0);rewrite Fg;reflexivity. }
pose proof Body as Body0;unfold YWQ in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YSy Yaao YacI,u2))as[ri zi]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br.
cbn[ValWord]in Br;rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Br;cbn[negb]in Br.
unfold YacI in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body eval]in Br;rewrite Mloc in Br.
replace(if 1 <? list.LENGTH[ValWord f;ValWord val]then Some(list.EL 1[ValWord f;ValWord val])else None)with(Some(ValWord val))in Br by reflexivity.
assert(Valid:is_valid_value u2 Local(strlit "binner")(ValWord val)=true).
{ unfold is_valid_value;change(match FLOOKUP(locals u2)(strlit "binner")with Some w=>bool_decide(shape_of(ValWord val)=shape_of w)|None=>false end=true).
unfold u2;rewrite YaA9;apply(proj2(bool_decide_spec _));reflexivity. }
rewrite Valid in Br;injection Br as <- <-.
set(u3:=set_var(strlit "binner")(ValWord val)u2)in Body.
assert(Ru3:reached QG.entry_call initial YarC u3)
by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ u2 u3 Br0)]).
assert(C3:code u3=Yi)by exact(YN _ _(proj1 M)_ _ Ru3).
unfold YarC in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval u3)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code u3)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(clock u3=?0)eqn:Cl2;[injection Body as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Entry2:QJ.entry_call u3(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(YbAA u3 pc2 ls2 sh2 C3 Entry2)as(-> & dw & sw & Ldw & Esw & Ld & Lsr).
rewrite ?fix_clock_evaluate in Body.
set(en2:=set_locals ls2(dec_clock u3))in *.
destruct(evaluate(union_body,en2))as[res2 fin]eqn:Run2.
destruct res2 as[[| | | |rv| |]|];try solve[injection Body as <- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as <- <-;exact(False_ind _ N)|injection Body as <- <-].
change(More(Yl fin)).
assert(Ren:reached QG.entry_call initial union_body en2)
by(eapply reached_child;[exact Ru3|exact(called_run _ _ _ u3 _ _ _ Entry2)]).
assert(Fu3:Yl u3=Yl u)by(change(Yl g0=Yl u);rewrite Fg;reflexivity).
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx0:Yl en2=Yl x0)by(rewrite Fx;change(Yl u3=Yl u);exact Fu3).
assert(Ebw:bw'=bw)by(rewrite Lb,Eb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YJw x0 h others v /\~Src v /\v<>ow)in Own.
destruct(Y2O x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
assert(Ov:Ywi x0 bw P).
{ pose proof(YbLw x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Own). }
assert(Oven:Ywi eg bw P)by(apply(YbLi x0 eg bw P);[rewrite Fx;reflexivity|exact Ov]).
assert(F1:f=n2w 1).
{ destruct(YOj eg g0 _ Run)as[E0|(st & vl & _ & _ & E1)].
- injection E0 as -> _;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as -> _;reflexivity. }
subst f.
destruct(YQM eg g0 bw key' val P C Lt Lk Oven Run)as((q & Iq & Aq & Bq & Rq) & NSrc & Nw).
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
destruct(List.in_split q others Iq)as(o1 & o2 & Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[I|[<-|I]];[left;exact I|exfalso;apply NSrc;rewrite <-Aq,Aqs;exact Psrc|right;exact I]. }
assert(Edw:dw=val).
{ unfold u3 in Ldw;rewrite YaA9 in Ldw;injection Ldw as ->;reflexivity. }
assert(Es3:eval u3(RField 2(Var Local(strlit "s")))=Some(ValWord src)).
{ cbn[eval];unfold u3;rewrite Yaal by discriminate;rewrite Lu2 by discriminate;rewrite Ls;reflexivity. }
assert(Esw':sw=src)by(rewrite Es3 in Esw;injection Esw as ->;reflexivity).
assert(HS:Ya en2(strlit "src")(Yv qs))by(unfold Ya;rewrite Aqs,<-Esw';exact Lsr).
assert(HD:Ya en2(strlit "dst")(Yv q))by(unfold Ya;rewrite Aq,<-Edw;exact Ld).
rewrite Eoth in T.
assert(Start:More(Yl x0))by(now rewrite Fx).
pose proof(YbLi x0 eg bw _ ltac:(rewrite Fx;reflexivity) (Floor x0 bw Start Eb Cb))as Age.
pose proof(YQM eg g0 bw key' val _ C Lt Lk Age Run)as Older.
exact(Hit x0 en2 fin h old o1 q o2 qs rv Ren Fx0 HS HD Peer ltac:(now rewrite Bqs,Bq)
Rq T Run2 ltac:(now rewrite Aq)Start).
Qed.
End QbYR.

Module QdCG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9 QY.
Import lemmas.
Import Qay3 Qbdl Qa4b.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QlE Qmx QfJ QBA Qds.
Import QnD QaBw QcD.
Import Qazi QAH QapD Qapc Qfo Qei Qcv Qac Qs5 QtA.
Import QajG Qi4.
 
Theorem YlEE {F}(root:prog 64)(start:state 64 F)owns bs ts arr o b(P:state 64 F->Prop):
code start=Yi ->
(forall u v r flag key src,reached root start YKE u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(YKE,u)=(r,v) ->YWf r ->
YaEP owns bs ts arr o b key src(Yl u) ->P(Yl u) ->
P(Yl v) /\YRl owns bs ts arr o b(Yl v) /\Yb0 owns(Yl u)(Yl v)) ->
forall s t r,reached root start storage_body s ->
FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->
evaluate(storage_body,s)=(r,t) ->YWf r ->
YRl owns bs ts arr o b(Yl s) ->P(Yl s) ->
P(Yl t) /\YRl owns bs ts arr o b(Yl t) /\Yb0 owns(Yl s)(Yl t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv More.
rewrite storage_body_iteration in R,E.
pose proof(YN _ _ C0 _ _ R)as C.
unfold YX2 in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(Ycsx s pc ls sh C Entry)as(-> & aw & idx & Ho & Lt & Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(YaPr,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Same:Yl u0=Yl en)
by exact(YBX(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))
_ Qa4b.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in *.
assert(Fu:Yl u=Yl s)by(change(Yl u0=Yl s);rewrite Same;reflexivity).
assert(Ru:reached root start YaPr u)
by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',Yl z'=Yl u ->YRl owns bs ts arr o b(Yl z')).
{ intros z' Fz;apply(Yfgk _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
change(P(Yl z) /\YRl owns bs ts arr o b(Yl z) /\Yb0 owns(Yl s)(Yl z)).
destruct(Yfdz u z r' Tail N)as[Fz|(w & r1 & z1 & G & Nz & Arm1 & N1 & Fz)];
[refine(conj _(conj(Back z Fz)_));rewrite Fz,Fu;[exact More|unfold Yb0;intros;reflexivity]|].
destruct Inv as(x0 & Fx & h & old & others & Src & bw & ow & Tx & Eb & Cb & Eo & Co & SrcP & Ov & Iv & Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(YamY x0 en(eq_trans Fx eq_refl))as(Dm & Mm).
destruct(YbAv x0 h owns bs ts arr old others ow Tx Co)as(q & _ & Aq & Rq).
destruct(Yb73 x0 h q Rq)as(keys & stride & K & S);rewrite Aq in K,S.
assert(Ien:Y72 en ow Src)by exact(Ycp6 x0 en ow Src Dm Mm Iv).
destruct(YcUU en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)
as[->|(key & src & -> & Psrc & Krow)].
- exfalso;apply Nz;cbn[YaW9 eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as <-;reflexivity.
- assert(Rg:reached root start YKE u).
{ assert(Hb:bool_decide(w=n2w 0)=false)
by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))
(branch_run _ YKE panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)
by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(P(Yl z) /\YRl owns bs ts arr o b(Yl z) /\Yb0 owns(Yl s)(Yl z));rewrite Fz,<-Fu.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |
exact Qa4b.one_nonzero|exact Arm1|exact N1| |rewrite Fu;exact More].
+ cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(YamY en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx & Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yc7i en x0 _ _ Dx Mx Krow)].
Qed.
End QdCG.

Module QcKm.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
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
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtA Qbng Qbdl Qa4b QajG Qay3.
Import QapD Qapc Q0O QUh QtH Qs5 Qfo QbD Qasw QaoN QFe.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Import Qac4 Qa4c QlE QnD QbH.

Import QbjF.

Import Qatu QbYN QbPj Qi4.
Import QdCG.
Theorem YeJb {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret(P:state 64 F->Prop):
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
reached(Yh guestFn_merge_tx_into_block)x Yv7 y ->
Yhn y h owns bs ts arr old others ->YSx y h old others Src bs ts bw ow ->
P(Yl y) ->
let o:=ValWord ow in let b:=ValWord bw in
(forall u v r flag key src,reached QG.entry_call initial YKE u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(YKE,u)=(r,v) ->YWf r ->
YaEP owns bs ts arr o b key src(Yl u) ->P(Yl u) ->
P(Yl v)) ->
evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->P(Yl z).
Proof.
intros M At Ry Ty(Cb & Co & SrcP & Own & Iv & Lnk)Init o0 b0 Arm Run.
pose proof(YN _ _(proj1 M)_ _ At)as Cx.
destruct storage_declarations as(_ & Eo & Eb).
destruct(Yfa3 _ x y z(fun o b st=>P st /\YRl owns bs ts arr o b st)ret Cx Ry)
as(o & b & Final & _);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite <-Eo;exact Ro))as(ow2 & ->).
destruct(load_word y _ b ltac:(rewrite <-Eb;exact Rb))as(bw2 & ->).
pose proof Ty as(_ & _ & _ & Gb & Gt & _).
pose proof(YbQL y _ bs bw2 Gb ltac:(rewrite <-Eb;exact Rb))as Cb2.
pose proof(YbQL y _ ts ow2 Gt ltac:(rewrite <-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as <-;rewrite Co in Co2;injection Co2 as <-.
split.
+ split;[exact Init|]. exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+ intros s t r Rs Lo Lb E N(Prior & Inv).
destruct(YlEE _ x owns bs ts arr(ValWord ow) (ValWord bw)P Cx
(fun u v r' flag key src Ru L1 L2 L3 Nf Eval Nr Rg Old=>
let Site:=Yn _ _ _ _ _ _ At Ru in
conj(Arm u v r' flag key src Site L1 L2 L3 Nf Eval Nr Rg Old)
(YcW1 initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)
u v r' flag key src Site L1 L2 L3 Nf Eval Nr Rg))
s t r Rs Lo Lb E N Inv Prior)as(End & Next & _).
exact(conj End Next).
- exact Final.
Qed.
End QcKm.

Module QcKn.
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
Import alignment.
Import QY QT Qah QU QtH QAH Qara Qba QnD QQ QbYR QaoN Q0O Qasw QtA Qab Qaf QJ Qac Qbf QaG QN Qaq Qar QG Qac4 Qa4b QajG Qa4c QaO Qad.
Import QlE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Import Permutation.


Local Abbreviation set_body:=(Yh guestFn_htab_set).
Theorem YjH5 {F}(initial:state 64 F)owns bs ts arr o b(More:state 64 F->Prop) (lower:N):
mapped initial ->
(forall u w en fin h bw ow key rv,
mapped u ->More(Yl u) ->b=ValWord bw ->o=ValWord ow ->
Yo u h ->Yj u bs 32=panSem.Word bw ->Yj u ts 32=panSem.Word ow ->
evaluate(YVt,u)=(None,w) ->Yl en=Yl w ->
YhJ w ow key ->
Ya en(strlit "t")bw ->Ya en(strlit "key")key ->Ya en(strlit "value")h ->
evaluate(set_body,en)=(Some(panSem.Return rv),fin) ->
(forall Pred:word 64->Prop,YgQ u bw(n2w 20*n2w 8)%w Pred ->Pred h ->
YgQ fin bw(n2w 20*n2w 8)%w Pred) ->
lower<=w2n h /\More(Yl fin)) ->
(forall x en fin h old o1 q o2 qs rv,
reached QG.entry_call initial union_body en ->Yl en=Yl x ->
Ya en(strlit "src")(Yv qs) ->Ya en(strlit "dst")(Yv q) ->
List.In qs(old++o1++o2) ->Yas qs=Yas q ->Yay x h q ->
Yhn x h owns bs ts arr old(o1++q::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
lower<=w2n(Yv q) ->More(Yl x) ->More(Yl fin)) ->
YcsL initial owns bs ts arr o b More.
Proof.
intros M Publish Hit u2 v2 r2 flag key src Ru2 Lb Ls G Body N Arm Given.
pose proof(YN _ _(proj1 M)_ _ Ru2)as C2.
assert(Hb:bool_decide(@n2w 64 1=n2w 0)=false)
by(destruct(bool_decide(@n2w 64 1=n2w 0))eqn:X;[apply bool_decide_spec in X;exfalso;exact(Qa4b.one_nonzero X)|reflexivity]).
unfold YWQ in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YSy Yaao YacI,u2))as[ri w2]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br;cbn[ValWord]in Br;rewrite Hb in Br;cbn[negb]in Br.
rewrite miss_names in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YVt,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|].
{ exfalso;injection Br as E1 E2;subst ri w2;injection Body as E3 E4;subst r2 v2.
pose proof(YbDy u2 w1 _ _ _ _ Ba N)as X;discriminate X. }
destruct ri as[ri|].
{ exfalso;injection Body as E3 E4;subst r2 v2.
pose proof(YbDy w1 w2 _ _ _ _ Br N)as X;discriminate X. }
assert(Rif:reached QG.entry_call initial(If YSy Yaao YacI)u2)
by(eapply reached_child;[exact Ru2|apply seq_left_run]).
assert(Rfresh:reached QG.entry_call initial Yaao u2).
{ pose proof(reached_child _ _ _ _ _ _ Rif(branch_run _ Yaao YacI u2(n2w 1)G))as Rb.
exact Rb. }
rewrite miss_names in Rfresh.
assert(Ralloc:reached QG.entry_call initial YVt u2)by(eapply reached_child;[exact Rfresh|apply seq_left_run]).
assert(Rpub:reached QG.entry_call initial YaJx w1)by(eapply reached_child;[exact Rfresh|exact(seq_right_run _ _ _ _ Ba)]).
assert(Runion:reached QG.entry_call initial YarC w2)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ _ _ Br0)]).
pose proof(path_mapped _ _ _ _ M Ru2)as M2.
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx2:Yl x0=Yl u2)by(rewrite Fx;reflexivity).
destruct(YamY x0 u2 Fx2)as(Dm2 & Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yapx x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)
as(top1 & dst & G1 & T1 & Lbin & Adst & Bdst & Rdst & Ne1 & Below1 & Loc1 & Dom1 & Byte1).
pose proof T as(H0 & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
 
assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YV q c n ->YA c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq & _ & Wq & Cq).
destruct(Ycu x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_ & _ & Up);unfold YA in Cw;lia. }
destruct(Y2O x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & Bqt & _)).
assert(Aqt:Yv qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybb x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YV q c n ->YA c n a ->memory w1 a=memory x0 a)
by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
 
pose proof(YP _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YaJx in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)
by(exists vs;auto).
destruct(YcA8 w1 pc ls sh Cw1 Es)as(-> & tw & kw & vw & Ltw & Ekw & Lvw & Lt & Lk & Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in *.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as <-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre & post & Eold).
set(P:=fun v=>YJw x0 h others v /\~Src v /\v<>ow)in Own.
set(Q:=fun v=>YJw w1 top1(dst::others)v /\~Src v /\v<>ow).
assert(Own1:YgQ w1(Yv rb)(n2w 20*n2w 8)%w Q).
{ apply(YUR w1 _ _ P Q);[|apply(Y59 x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ysd x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q & Iq & Aq & _) & _);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:YhJ w1(Yv qt)key)by(apply(Yb06 x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YCd w1 rb)by exact(YXY x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Ya7w w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb
(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)
as(stop & new & Gs & T2 & Lnk2 & Own2 & Keep2 & Dom2 & Byte2).
 
set(w2:=set_locals(locals w1)fs)in *.
assert(Cw2:code w2=Yi)by exact(YN _ _(proj1 M)_ _ Runion).
unfold YarC in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval w2)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code w2)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(clock w2=?0)eqn:Cl2;[injection Body as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Eu:QJ.entry_call w2(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(YbAA w2 pc2 ls2 sh2 Cw2 Eu)as(-> & dw & sw & Ldw & Esw & Ld & Lsr).
rewrite ?fix_clock_evaluate in Body.
set(eu:=set_locals ls2(dec_clock w2))in *.
destruct(evaluate(union_body,eu))as[res2 fu]eqn:Ru.
destruct res2 as[[| | | |rv2| |]|];try solve[injection Body as <- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as <- <-;exact(False_ind _ N)|injection Body as <- <-].
change(More(Yl fu)).
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
assert(Esw':sw=src)by(change(eval w1(RField 2(Var Local(strlit "s")))=Some(ValWord sw))in Esw;cbn[eval]in Esw;rewrite Ls1 in Esw;injection Esw as ->;reflexivity).
subst dw sw.
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
assert(Ren:reached QG.entry_call initial union_body eu)by(eapply reached_child;[exact Runion|exact(called_run _ _ _ w2 _ _ _ Eu)]).
set(old':=pre++Ydt rb new::post).
assert(InRows2:forall q,List.In q others ->List.In q(pre++post++dst::others))
by(intros q I;rewrite !List.in_app_iff;cbn[List.In];tauto).
assert(ReadyD:Yay fs stop dst).
{ apply(Ysd w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
assert(Values:forall Pred:word 64->Prop,YgQ u2 bw(n2w 20*n2w 8)%w Pred ->Pred h ->
YgQ fs bw(n2w 20*n2w 8)%w Pred).
{ intros Pred V0 Vh.
assert(Old:YgQ x0 bw(n2w 20*n2w 8)%w Pred).
{ change(YgQ(Yl x0)bw(n2w 20*n2w 8)%w Pred);rewrite Fx2;exact V0. }
assert(Before:YgQ w1(Yv rb)(n2w 20*n2w 8)%w Pred).
{ apply(Y59 x0 w1 h rb _ Pred Rrb);[rewrite Arb;exact Old|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]. }
destruct(Ya7w w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Pred Mw1 eq_refl T1 Lnk1 Before Vh Brb
(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)
as(_ & _ & _ & _ & _ & After & _).
rewrite Arb in After;exact After. }
rewrite Aqt in Key1.
destruct(Publish u2 w1 es fs h bw ow key rv M2 Given Eb Eo
ltac:(change(Yo(Yl u2)h);rewrite <-Fx2;exact H0)
ltac:(change(Yj(Yl u2)bs 32=panSem.Word bw);rewrite <-Fx2;exact Cb)
ltac:(change(Yj(Yl u2)ts 32=panSem.Word ow);rewrite <-Fx2;exact Co)
Ba eq_refl Key1 Lt Lk Lv Rs Values)as(Age & Next).
exact(Hit fs eu fu stop old' []dst others qs rv2 Ren eq_refl
ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)
ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Ru
ltac:(now rewrite Adst)Next).
Qed.
End QcKn.

Module Qb4k.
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
Import alignment.
Import QY QT QU QoG QAH Qs5 QQ QbYR QaoN QcKm QcKn QtA QJ Qac QN Qar QG Qatu Qad.
Import QlE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Theorem Ygou {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret(More:state 64 F->Prop) (lower:N):
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
reached(Yh guestFn_merge_tx_into_block)x Yv7 y ->
Yhn y h owns bs ts arr old others ->YSx y h old others Src bs ts bw ow ->
More(Yl y) ->
let o:=ValWord ow in let b:=ValWord bw in
(forall x bw,More(Yl x) ->b=ValWord bw ->Yj x bs 32=panSem.Word bw ->
Ywi x bw(fun v=>lower<=w2n v)) ->
(forall u w en fin h bw ow key rv,
mapped u ->More(Yl u) ->b=ValWord bw ->o=ValWord ow ->
Yo u h ->Yj u bs 32=panSem.Word bw ->Yj u ts 32=panSem.Word ow ->
evaluate(YVt,u)=(None,w) ->Yl en=Yl w ->
YhJ w ow key ->
Ya en(strlit "t")bw ->Ya en(strlit "key")key ->Ya en(strlit "value")h ->
evaluate(set_body,en)=(Some(panSem.Return rv),fin) ->
(forall Pred:word 64->Prop,YgQ u bw(n2w 20*n2w 8)%w Pred ->Pred h ->
YgQ fin bw(n2w 20*n2w 8)%w Pred) ->
lower<=w2n h /\More(Yl fin)) ->
(forall x en fin h old o1 q o2 qs rv,
reached QG.entry_call initial union_body en ->Yl en=Yl x ->
Ya en(strlit "src")(Yv qs) ->Ya en(strlit "dst")(Yv q) ->
List.In qs(old++o1++o2) ->Yas qs=Yas q ->Yay x h q ->
Yhn x h owns bs ts arr old(o1++q::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
lower<=w2n(Yv q) ->More(Yl x) ->More(Yl fin)) ->
evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->More(Yl z).
Proof.
intros M At Ry Top Seed Init o b Floor Publish Hit Run.
exact(YeJb initial x y z h owns bs ts arr old others Src bw ow ret More M At Ry Top Seed Init
(Yi6Y initial owns bs ts arr o b More lower M
(YjH5 initial owns bs ts arr o b More lower M Publish Hit)Floor Hit)Run).
Qed.
End Qb4k.

Module Q46.
Import QYY QbTJ QaRd.
Import Qb4j Q7c.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QjO Qjj.
Import QAh.
Import QbKB QOr QbrN Qaro QmF Qbf QdL QbC QfG.
Import QbDz QcbL.
Import Qah QbYJ QUb QFv QYu QCf.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import QckB QckC QtA Qbng.
Import QbTI QcbM Qa4c Qac4 QlE.

Import QcbN Qb4k Qatu QbKD QajG QYP Qs5 QAH QaoN QoG QcD.
Local Abbreviation set_body:=(Yh guestFn_htab_set).

Lemma YgoE {F}(origin s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:
YbJ8 origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit s ->
Ywi s bw(fun v=>limit<=w2n v).
Proof.
intros((_ & h & parts & records & zones & os & fs & ix & H & _ & B & _ & _ & Strong & _) & (Slot & _) & _ & _ & _ & Values & _).
destruct(YawH s bs _ _(Build_record_table 32 20 24 32)B
ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto))as(rb & I & (_ & Addr) & Width & _).
change(Yj s bs 32=panSem.Word(Yv rb))in Addr;rewrite Slot in Addr;injection Addr as ->.
change(Yas rb=20)in Width.
apply(YbLw s h rb);[exact(Strong rb(in_or_app _ _ _(or_introl I))(or_introl I))|].
rewrite Width;exact Values.
Qed.

 
Import QayU QjG.
Definition Ybhk {F}(s:state 64 F)bs(arr:word 64):=
(exists bw,Yj s bs 32=panSem.Word bw /\
YgQ s bw(n2w 20*n2w 8)%w(fun v=>w2n arr+128<=w2n v)) /\
exists bound dir,YaYo s bs dir bound /\
forall hp,Yo s hp ->w2n bound<=w2n hp.

Theorem YjFo {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h regions old others Src bw ow ret:
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
let More:=YbJ8 y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
reached(Yh guestFn_merge_tx_into_block)x Yv7 y ->
Yhn y h regions bs tx arr old others ->YSx y h old others Src bs tx bw ow ->
Inv y ->Yd5 y bw ->
(forall u w en fin new bw0 ow0 key rv,
mapped u ->More(Yl u) ->bw=bw0 ->ow=ow0 ->
Yo u new ->Yj u bs 32=panSem.Word bw0 ->Yj u tx 32=panSem.Word ow0 ->
evaluate(YVt,u)=(None,w) ->Yl en=Yl w ->
YhJ w ow0 key ->
Ya en(strlit "t")bw0 ->Ya en(strlit "key")key ->Ya en(strlit "value")new ->
evaluate(set_body,en)=(Some(panSem.Return rv),fin) ->
(forall Pred:word 64->Prop,YgQ u bw0(n2w 20*n2w 8)%w Pred ->Pred new ->
YgQ fin bw0(n2w 20*n2w 8)%w Pred) ->
w2n h<=w2n new /\More(Yl fin)) ->
evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->
YaYo z bs dir h /\(forall top,Yo z top ->w2n h<=w2n top) /\Ybhk z bs arr /\Inv z /\Y2Q y z dir /\YKt y z /\forall a,YgB pl bo a ->memory z a=memory y a.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Publish Run.
pose proof Top as(Ptr & _).
pose proof Seed as(Cb & Co & _).
assert(Init:More(Yl y)).
{ pose proof(Y3s y(Yl y)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as Ly.
destruct(Y2O y h regions bs tx arr old others bw Top Cb)as(rb & I & Addr & Sz & Rb).
split;[exact Ly|split;[exact(conj Cb Co)|]].
destruct Ly as(G & hp & parts & records & zones & os & fs & ix & H & Dir & _ & _ & _ & _ & _ & Name & _ & _ & Ix & _).
assert(hp=h)by(change(Yo y hp)in H;unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst hp.
split;[exact(conj(Yg67 _ _ _ _ _ _ _ h ix G H Name Ix)(YFa y(Yl y)eq_refl))|].
split;[exact(Yhiy y(Yl y)_ _ _ _ _ eq_refl Dir)|split].
- intros q Q;unfold Yo in Q,H;rewrite H in Q;injection Q as <-;lia.
- split;[|intros;reflexivity].
rewrite <-Addr in Empty|-*;exact(proj1(YclR y h rb _ _ Rb Empty)). }
assert(End:More(Yl z)).
{ refine(Ygou initial x y z h regions bs tx arr old others Src bw ow ret More(w2n h)
M At Ry Top Seed Init _ _ _ Run).
- intros w v V E _;injection E as <-.
exact(YgoE y(Yl w)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ V).
- intros u w en fin new b o key rv Mu U B O;injection B as <-;injection O as <-.
exact(Publish u w en fin new bw ow key rv Mu U eq_refl eq_refl).
- intros st en fin hp os o1 dst o2 src rv.
exact(YgoF initial y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ st en fin hp regions os o1 dst o2 src rv M). }
assert(Front:YaYo z bs dir h).
{ pose proof Live as(_ & hp & parts & records & zones & _ & _ & _ & H & Dir & _).
assert(hp=h)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H).
subst hp;destruct(Ykg9 y(Yl z)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow h parts records zones Dir End)as(_ & (m & ps & rs & zs & D & Read) & Target).
split;[exists m,ps,rs,zs;exact(conj(Yty(Yl z)z m dir ps rs zs eq_refl D)Read)|exact Target]. }
destruct End as(Final & (Tab & _) & (_ & Trace) & (_ & Carry) & Limit & Term & Keep).
split;[exact Front|split;[exact Limit|split]].
{ split;[|exists h,dir;exact(conj Front Limit)].
exists bw;split;[exact Tab|].
pose proof Top as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & _).
destruct Term as(nodes & next & N1 & N2 & Terms).
exists nodes,next;split;[exact N1|split;[exact N2|]].
intros i v It Leaf Link;exact(N.le_trans _ _ _ Bound(Terms i v It Leaf Link)). }
exact(conj(Y3s(Yl z)z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)(conj(fun area R=>YbVy(Yl z)z dir eq_refl area(Carry area R)) (conj(YBD y(Yl z)z Trace(YFa _ _ eq_refl))Keep))).
Qed.
End Q46.

Module Qc4C.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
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
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtA Qbng Qbdl Qa4b QajG Qay3.
Import QapD Qapc Q0O QUh QtH Qs5 Qfo QbD Qasw QaoN QFe.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Import Qac4 Qa4c QlE QnD QbH.

Import QbjF.

Import Qatu QcD.
Theorem Yc8u {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec Src bw ow:
mapped initial ->reached QG.entry_call initial(YAH off)s ->
List.In bspec(block_rows++[YaC]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->
Yhn s hp owns bs ts arr old others ->YSx s hp old others Src bs ts bw ow ->
Yd5 s bw ->evaluate(YAH off,s)=(None,t) ->
exists h old',w2n hp<=w2n h /\Yhn t h owns bs ts arr old' others /\YSx t h old' others Src bs ts bw ow /\Yd5 t bw.
Proof.
intros M At Ib Ob It Ot Wd Off T(Cb & Co & SrcP & Own & Iv & Lnk)Empty Run.
destruct(YcDS initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)
as(h & pre & dst & post & a & Eold & Sdst & G & T2 & Keep & Dom & Byte).
pose proof T as(H & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
assert(NDold:List.NoDup(map Yv old))by(rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND)).
destruct(YcJy s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(r32 & _ & (S32 & _)).
assert(A32:Yv r32=bw)by(cbn[record_offset]in S32;pose proof(proj2 S32)as E;rewrite Cb in E;injection E as ->;reflexivity).
rewrite A32 in S32.
assert(Dne:Yv dst<>bw).
{ apply(Yaqj s bs _ old Bind NDold bspec(Build_record_table 32 20 24 32)_ _ Ib ltac:(cbn;tauto));
[rewrite Ob;cbn[record_offset];exact Off|rewrite Ob;exact Sdst|exact S32]. }
destruct(Y2O s hp owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
set(rows:=pre++post++others).
assert(Irbr:List.In rb rows).
{ rewrite Eold in Irb;apply List.in_app_or in Irb;unfold rows;rewrite !List.in_app_iff.
destruct Irb as[I|[E|I]];[tauto|exfalso;apply Dne;rewrite E;exact Arb|tauto]. }
assert(KeepOf:forall q,List.In q rows ->forall c n x,YV q c n ->YA c n x ->memory t x=memory s x)
by(intros q I c n x Seg Cw;exact(Keep c n x(or_intror(ex_intro _ q(conj I Seg)))Cw)).
assert(Oth:forall q,List.In q others ->List.In q rows)by(intros q I;unfold rows;rewrite !List.in_app_iff;tauto).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & _ & _)).
assert(Aqt:Yv qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++Ydt dst a::post);split;[exact G|split;[exact T2|split]].
2:{ unfold Yd5,Yj in *.
rewrite(KeepOf rb Irbr(Yv rb)88 _(or_introl(conj eq_refl eq_refl)));[exact Empty|].
destruct Rrb as(Base & _ & Wide & Live).
pose proof(YgU _ _ _ _ _ _ Live Base Wide(Yv rb)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
unfold YA;rewrite Arb in *;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite(YagW s t hp owns bs ts arr old others rows bs 80 32 T OB ltac:(lia)Keep);exact Cb|].
split;[rewrite(YagW s t hp owns bs ts arr old others rows ts 72 32 T OT ltac:(lia)Keep);exact Co|].
split;[exact SrcP|split].
{ apply(YUR t _ _(fun v=>YJw s hp others v /\~Src v /\v<>ow)).
- intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[exact Iq|split;[exact Aq|split;[exact Bq|]]].
exact(Ysd s t hp h q Rq G Dom Byte(KeepOf q(Oth q Iq))).
- rewrite <-Arb;apply(Y59 s t hp rb _ _ Rrb);[rewrite Arb;exact Own|exact Dom|exact(KeepOf rb Irbr)]. }
split.
{ destruct T2 as(_ & _ & _ & _ & _ & _ & _ & _ & Grp2 & _).
rewrite <-Aqt;apply(Yb1P s t h qt Src);[rewrite Aqt;exact Iv| |exact Dom|exact(KeepOf qt(Oth qt Iqt))].
exact(proj1(proj1 Grp2 qt(List.in_or_app _ _ _(or_intror Iqt)))). }
intros r Ir Ar;apply List.in_app_or in Ir;destruct Ir as[Ir|[E|Ir]].
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;left;exact Ir).
exact(YXY s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
- exfalso;apply Dne;rewrite <-Ar,<-E;reflexivity.
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;right;right;exact Ir).
exact(YXY s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
Qed.
End Qc4C.

Module Qc4D.
Import QYY QbTJ QaRd.
Import Qb4j Q7c.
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
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import QAH Q2L QbT Qdp.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QON QbTI QcbM QbDz QcqT QbYQ QbTH QdJ Qjj QiI QjS.
Theorem Ygts {F}(origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)br dst key value ret limit(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->
YZ s bs tx msg fence first owns ->YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaC]) ->Yj s bs(record_offset br)=Word dst ->
Yaqg s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(YbhI s tx msg owns limit /\YKt origin s) ->YccP origin s dir limit ->
YxM t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
(YbhI t tx msg owns limit /\YKt origin t) /\YccP origin t dir limit /\
forall h h',Yo s h ->Yo t h' ->w2n h<=w2n h'.
Proof.
intros BsO TxO FenceO M(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & Dir & CatalogB & _ & _ & Strong & Sep & Name & _ & _ & IR & IA & _)
Bin D Operand ArgD Key Val Run((OldBound & Sides & Idx) & PrevIx) ((h0 & b0 & t0 & z0 & Dir0 & Low0) & Carry)
(_ & _ & _ & _ & _ & _ & _ & _ & (_ & Acc & _) & _).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Ybg s bs _ _ br Block Bin)as(pre & target & post & Old & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
destruct(YawH s bs _ _ br CatalogB Bin)as(q & I & (_ & Slot) & _).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya6 s hp hp q target(YaO s hp q Rq)Rt);congruence);subst q.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybb s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(YbC1 s hp tx br owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit & Q).
destruct(YbKg s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Arg:Ya s(strlit "t")(Yv target))by congruence.
assert(SR:forall r,List.In r(fresh++warm) ->Ybb s hp r).
{ intros r J;refine(proj1(proj1 Gr r _));apply in_or_app;right;right;unfold tail;apply in_or_app;now right. }
split.
- assert(IX:Yay t top index).
{ destruct IR as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros c k x Seg Cell.
destruct(YgU _ _ _ _ _ _ Live L Wide c k Seg)as(CL & CK & CE).
refine(YcUH s t hp target key value ret c k Rq M Ptr Max Arg Key Val CL CK CE _ Run x Cell).
intros d l J;destruct(IA d l c k(or_intror(or_intror(ex_intro _ target(conj(in_or_app _ _ _(or_introl I))J))))Seg);[now right|now left]. }
split.
2:{ refine(YBD origin s t PrevIx(YdUm s t hp top index Ptr IR Name P IX _)).
rewrite(YA5 s t ret M Run)by(cbn;tauto);exact Name. }
refine(Ye7Y t tx msg owns limit top fresh warm index OldBound _ _ _ _(YaO t top index IX)_).
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxO|exact C]]|exact Tx].
intros row J;unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;reflexivity || (vm_compute;discriminate).
+ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceO|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
+ intros r J;refine(proj1(proj1 Group r _));apply in_or_app;right;right;unfold tail;apply in_or_app;now right.
+ rewrite(YA5 s t ret M Run)by(cbn;tauto);exact Name.
+ intros r[<-|J];[exact(Idx hp index Name IR)|exact(Sides hp fresh warm Tx Warm SR r J)].
- split.
2:{ intros u v U V;unfold Yo in U,V,P;rewrite Ptr in U;rewrite P in V;injection U as <-;injection V as <-;exact(proj1 Span). }
assert(h0=hp)by(destruct Dir0 as(A0 & _);unfold Yo in A0;rewrite Ptr in A0;now injection A0);subst h0.
pose proof(YciZ s hp dir parts b0 records t0 zones z0 Dir Dir0)as Both.
set(ps:=joined_parts parts b0)in *;set(rs:=Yayx records t0)in *;set(zs:=Yaqz zones z0)in *.
assert(Read:forall c k,Yea s hp dir ps rs zs c k ->forall x,YA c k x ->memory t x=memory s x).
{ intros c k J x Cell;destruct(YmL s hp dir ps rs zs Both c k J)as(CL & CK & CE).
refine(YcUH s t hp target key value ret c k Rq M Ptr Max Arg Key Val CL CK CE _ Run x Cell).
intros d l Seg.
destruct(Yci0 parts b0 records t0 zones z0 d l(or_introl(Sep target(in_or_app _ _ _(or_introl I))d l Seg)))as(Cover & Rows & Lists).
destruct Both as(_ & _ & _ & _ & _ & Cat).
exact(YA7 s hp dir ps rs zs d l Cat Cover Rows Lists c k J). }
split.
2:{ intros area StartArea;exact(Yamk s t hp top dir ps rs zs Both M Dom Byte P(proj1 Span)
(eq_trans Acc(eq_sym(proj1(proj2 Dir))))Read area(Carry area StartArea)). }
exists top,ps,rs,zs;split.
+ exact(YoN s t hp top dir ps ps rs zs Both M Dom Byte P(proj1 Span)
(or_introl eq_refl)(eq_trans Acc(eq_sym(proj1(proj2 Dir))))Read).
+ intros c k J;apply Low0;apply(YeiW s hp dir parts b0 records t0 zones z0 c k Dir0).
exact(YvN s t hp top dir ps ps rs zs Both Read c k J).
Qed.
End Qc4D.

Module Qc4E.
Import QYY QbTJ QaRd.
Import Qb4j Q7c.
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
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import Qbf QacU QbI QaQ2 QmF Qah Qgt Qe0 Qac.
Import Qamp QbTI QcbM QbDz QcbN QbrN Qbs QaoN QbtV.
Theorem YgoG {F}(origin u w en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped u ->w2n msg+176<=w2n packet ->
YbJ8 origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(Yl u) ->
evaluate(YVt,u)=(None,w) ->Yl en=Yl w ->
mapped en /\Inv en /\YanW en bs tx bw ow /\(YbhI en tx msg owns limit /\YKt origin en) /\YccP origin en dir limit /\
(forall top,Yo en top ->limit<=w2n top) /\
(forall a,YgB pl bo a ->memory en a=memory origin a).
Proof.
intros bytes owns Inv Mu Gap(Live & Cells & (Side & Orig) & Old & Floor & _ & Early)Alloc Fr.
destruct(YcW u w(Some(strlit "binner"))_ _ Alloc)as(body & ls & rt & rv & t & (vs & Args & Lookup & Tick) & Run & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite(proj1 Mu)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YcUm _ _ _ _ _ _ D Lookup)as(-> & K & C).
set(s:=set_locals ls(dec_clock u))in *.
assert(M:mapped s)by exact Mu.
assert(I:Inv s)by exact(Y3s(Yl u)s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live).
destruct(Yevm s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv M Gap I K C Run)as(Final & Same).
pose proof(Yejh s t bs tx msg fence first owns bw ow rv M(proj1 I)Cells Run)as Rec.
pose proof(proj1 I)as Groups.
pose proof Groups as(hp & old & fresh & warm & H & A & Hi & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(Yc7y s bs tx msg fence first owns Groups)as(h & r & d & ac & sc & H' & _ & _ & _ & (Base & Width & Wide & Rep) & _).
unfold Yo in H,H';rewrite H in H';injection H' as <-.
destruct(Ycu s hp _ _ _ _ Rep Base Wide(Yv r)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
destruct(Y4k s t hp 32 32 4 rv M H ltac:(lia)Hi A ltac:(vm_compute;reflexivity)K C Run)
as(_ & top & End & Al & Size & New).
pose proof(Yafw s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key InK;pose proof((proj1(forallb_forall _ _))YcUl key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(Yao key _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(E:Yl en=Yl t)by(now rewrite Fr).
assert(Grow:w2n hp<=w2n top)by lia.
assert(Stop:Yo en top)by(change(Yo(Yl en)top);rewrite E;exact End).
assert(De:memaddrs en=memaddrs u)by exact(eq_trans(f_equal(@memaddrs 64 F)E)Dom).
assert(Be:be en=be u)by exact(eq_trans(f_equal(@be 64 F)E)Byte).
assert(Keys:globals en=globals t)by exact(f_equal(@globals 64 F)E).
assert(Low:forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YA p n x ->memory en x=memory u x).
{ intros p l x _ _ L Wd;rewrite(f_equal(fun st=>memory st x)E : memory en x=memory t x).
apply Keep;unfold YA in Wd;pose proof(Floor hp H);lia. }
split;[change(mapped(Yl en));rewrite E;exact(YP _ _ _ _ Run M)|].
split;[exact(Y3s t en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Final)|].
split;[change(YanW(Yl en)bs tx bw ow);rewrite E;exact Rec|].
split.
- destruct Live as(G & h0 & _ & _ & _ & _ & _ & ix & P & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ix & _).
split.
2:{ refine(YBD origin(Yl u)en Orig _).
assert(h0=hp)by(change(Yo s h0)in P;unfold Yo in P,H;rewrite H in P;now injection P);subst h0.
exact(Ygtt(Yl u)en tx msg owns limit hp top ix H Stop Grow Name Ix Side De Be
ltac:(rewrite Keys;exact(Names(Yae false)ltac:(cbn;tauto)))Low). }
exact(Yc9E(Yl u)en bs tx msg fence first owns limit h0 ix G P
ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix Side De Be
ltac:(rewrite Keys;exact(Names(Yae false)ltac:(cbn;tauto)))Low).
- split;[exact(YdcU origin(Yl u)en hp top dir limit Mu H Stop Grow De Be
ltac:(rewrite Keys;exact(Names(strlit "bal_accounts")ltac:(cbn;tauto)))Low Old)|split].
+ intros q Q;unfold Yo in Stop,Q;rewrite Stop in Q;injection Q as <-;exact(N.le_trans _ _ _(Floor hp H)Grow).
+ intros x X;exact(eq_trans(f_equal(fun st=>memory st x)E)(eq_trans(Same x X)(Early x X))).
Qed.
End Qc4E.

Module Qc4F.
Import QYY QbTJ QaRd.
Import QayU.
Import Qb4j Q7c.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QjO Qjj.
Import QAh.
Import QbKB QOr QbrN Qaro QmF Qbf QdL QbC QfG.
Import QbDz QcbL.
Import Qah QbYJ QUb QFv QYu QCf.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import QckB QckC QtA Qbng.
Import QbTI QcbM Qa4c Qac4 QlE.

Import QcbN Qb4k Qatu QbKD QajG QYP Qs5 QAH QaoN QoG QcD.
Local Abbreviation set_body:=(Yh guestFn_htab_set).

Import Q46 Qc4D Qc4E QcbE QON.
Theorem YjFp {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h regions old others Src bw ow ret:
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
let More:=YbJ8 y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
reached(Yh guestFn_merge_tx_into_block)x Yv7 y ->
Yhn y h regions bs tx arr old others ->YSx y h old others Src bs tx bw ow ->
Inv y ->Yd5 y bw ->w2n msg+176<=w2n packet ->
evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->
YaYo z bs dir h /\(forall top,Yo z top ->w2n h<=w2n top) /\Ybhk z bs arr /\Inv z /\Y2Q y z dir /\YKt y z /\forall a,YgB pl bo a ->memory z a=memory y a.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Gap Run.
refine(YjFo initial x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h regions old others Src bw ow ret M At Ry Top Seed Live Empty _ Run).
intros u w en fin new bw0 ow0 key rv Mu Start <- <- Hp B T Alloc Frame Row Tab K V StoreRun Values.
destruct(YgoG y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)
Mu Gap Start Alloc Frame)as(Me & Before & Cells & Side & Old & Limit & Early).
assert(Key:YhJ en ow key).
{ change(YhJ(Yl en)ow key);rewrite Frame;exact Row. }
destruct(YdZN en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv
Me Before(proj1 Cells)(proj2 Cells)Key Tab K V StoreRun)as(After & Same).
pose proof(YdBb en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv
Me Before Cells Key Tab K V StoreRun)as Rec.
destruct(Ygts y en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Build_record_table 32 20 24 32)bw key new rv(w2n h)owns
ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me(proj1 Before)(proj2 Before)
ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)
ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])
Tab K V StoreRun Side Old(proj2 After))as((SideT & TraceT) & OldT & Grow).
destruct Start as(_ & _ & _ & _ & Floor & Term & _).
pose proof(Floor new Hp)as Age.
pose proof After as(G & hp & _ & _ & _ & _ & _ & ix & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ix & _).
split;[exact Age|].
split;[exact(Y3s fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl After)|split;[exact Rec|split]].
- split;[|exact(YBD y fin(Yl fin)TraceT(YFa _ _ eq_refl))].
exact(Yc9E fin(Yl fin)bs tx msg fence first owns(w2n h)hp ix G H
ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix SideT eq_refl eq_refl eq_refl ltac:(intros;reflexivity)).
- split;[exact(YdcU y fin(Yl fin)hp hp dir(w2n h)
(YP _ _ _ _ StoreRun Me)H H(N.le_refl _)eq_refl eq_refl eq_refl ltac:(intros;reflexivity)OldT)|].
split;[|split].
+ destruct(proj1 Before)as(h0 & _ & _ & _ & Ptr & _).
intros q Q;exact(N.le_trans _ _ _(Limit h0 Ptr)(Grow h0 q Ptr Q)).
+ exact(Values _ Term Age).
+ intros a A;exact(eq_trans(Same a A)(Early a A)).
Qed.
End Qc4F.

Module Qc4G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QCf Qbb QbM QY QT Qah QU QZ Qg6 QAH QQ Q2L Qa9 Qdp QbW QYP QaG QaR Qaq QAh Qar Qfv Qatu QaO Qad Qbm QaT QeE Qcd Qcb.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Local Abbreviation setter := (Yh guestFn_htab_set).
Import QON.
Theorem Yfwv {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)br dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->
YZ s bs tx msg fence first owns ->YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaC]) ->Yj s bs(record_offset br)=Word dst ->
Yaqg s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
record_offset br<>72 ->YcB s bs ->YcB t bs.
Proof.
intros BsO TxO FenceO M(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & CatalogB & _ & _ & Strong & _)Bin D Operand ArgD Key Val Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Ybg s bs _ _ br Block Bin)as(pre & target & post & Old & ((Ddom & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
assert(NDold:List.NoDup(map Yv old)).
{ rewrite List.map_app in ND;apply List.NoDup_app_remove_r in ND.
rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND). }
rewrite Eq in Gr,ND.

destruct(YawH s bs _ _ br CatalogB Bin)as(q & I & (_ & Slot) & _).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya6 s hp hp q target(YaO s hp q Rq)Rt);congruence);subst q;clear I.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybb s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(YbC1 s hp tx br owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit & Q).
destruct(YbKg s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
intros Off(h0 & item & Entry & Slot & R & Size).
unfold Yo in Entry;rewrite Ptr in Entry;injection Entry as <-.
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block In)as(xs & r & ys & E & Sq & _).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Ir:List.In r(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;auto).
assert(Id:item=r).
{ apply(Ya6 s hp hp item r(proj1 R)(proj1(proj1 Gr r Ir))).
pose proof(proj2 Sq)as Qs;pose proof(proj2 Slot)as V;cbn[YaC record_offset]in Qs;congruence. }
subst item.
assert(Ne:Yv target<>Yv r).
{ refine(Yaqj s bs _ old Block NDold br YaC _ _ Bin In Off _ Sq).
split;[exact Ddom|congruence]. }
assert(Peers:List.In r(pre++tail)).
{ apply in_app_or in Ir as[I0|[I0|I0]];[apply in_or_app;auto|congruence|apply in_or_app;auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(L:YaM t hp r).
{ apply(Yed s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;auto|exact C]. }
assert(J:List.In r(pre++Ydt target arrays::tail)).
{ apply in_app_or in Peers;apply in_or_app;cbn[List.In];tauto. }
exists top,r;split;[exact P|split;[|exact(conj(conj(proj1(proj1 Group r J))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yj;rewrite(W bs 80 _ BsO);[exact(proj2 Slot)|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc4G.

Module QdCH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbb QY QT QU QZ Qg6 Qbng QQ QtA QJ Qac QbW QN Qaq Qar QG QaO Qad Qbm QeE Qcd Qcb.
Open Scope N_scope.
Import alignment.

Import SourceSemantics Parameters.
Import extra.
Import asm.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

 
Theorem Yje1 {F}(initial s en fin t:state 64 F)hp owns bs ts arr old o1 dst o2 src rv:
mapped initial ->reached QG.entry_call initial union_body en ->
Yl en=Yl s ->Yl t=Yl fin ->
Ya en(strlit "src")(Yv src) ->Ya en(strlit "dst")(Yv dst) ->
List.In src(old++o1++o2) ->Yas src=Yas dst ->Yay s hp dst ->
Yhn s hp owns bs ts arr old(o1++dst::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
YcB s bs ->YcB t bs.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD Top Run(h & item & Entry & Slot & R & Size).
destruct(YcUq initial s en fin t hp owns bs ts arr old o1 dst o2 src rv
M Root Fen Ft Src Dst Peer Width ReadyD Top Run)as(top & a & Grow & (P & _ & _ & _ & _ & _ & _ & Post & _) & _ & Keep).
destruct Top as(Ptr & _ & _ & _ & _ & Block & _ & _ & Gr & _ & _ & Bounds & _ & _ & _ & O & _).
unfold Yo in Entry,Ptr;rewrite Ptr in Entry;injection Entry as <-.
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block In)as(xs & r & ys & E & Sq & _).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Id:item=r).
{ apply(Ya6 s hp hp item r(proj1 R)(proj1(proj1 Gr r(in_or_app _ _ _(or_introl Member))))).
pose proof(proj2 Sq)as Q;pose proof(proj2 Slot)as V;cbn[YaC record_offset]in Q;congruence. }
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(D0 & _ & B0 & _).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Ft,<-Fen;exact D0).
assert(Byte:be t=be s)by(change(be(Yl t)=be(Yl s));rewrite Ft,<-Fen;exact B0).
assert(L:YaM t hp r).
{ apply(Yed s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;split;[apply in_or_app;auto|exact Seg]|exact C]. }
exists top,r;split;[exact P|split;[|exact(conj(conj(YaO t top r(Post r Member))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yj;rewrite(Keep bs 80 _(or_introl O));[exact(proj2 Slot)|].
pose proof(Bounds bs 80 O);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QdCH.

Module QdCI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qas QY Qjc QT QacU QbC QZ Qamp Qaro Qg6 QQ QbtV QaoN QcbN QbrN Qac QbI Qbs QaQ2 Qbf QN Qaq Qar Qad QeE.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Theorem YjET {F}(origin u w en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=@YLo F bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped u ->w2n msg+176<=w2n packet ->
YbJ8 origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(Yl u) ->
evaluate(YVt,u)=(None,w) ->Yl en=Yl w ->
YcB u bs ->YcB en bs.
Proof.
intros bytes owns Inv Mu Gap(Live & Cells & Side & Old & Floor & _ & Early)Alloc Fr.
destruct(YcW u w(Some(strlit "binner"))_ _ Alloc)as(body & ls & rt & rv & t & (vs & Args & Lookup & Tick) & Run & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite(proj1 Mu)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YcUm _ _ _ _ _ _ D Lookup)as(-> & K & C).
set(s:=set_locals ls(dec_clock u))in *.
assert(M:mapped s)by exact Mu.
assert(I:Inv s)by exact(Y3s(Yl u)s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live).
destruct(Yevm s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv M Gap I K C Run)as(Final & Same).
pose proof(Yejh s t bs tx msg fence first owns bw ow rv M(proj1 I)Cells Run)as Rec.
pose proof(proj1 I)as Groups.
pose proof Groups as(hp & old & fresh & warm & H & A & Hi & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(Yc7y s bs tx msg fence first owns Groups)as(h & r & d & ac & sc & H' & _ & _ & _ & (Base & Width & Wide & Rep) & _).
unfold Yo in H,H';rewrite H in H';injection H' as <-.
destruct(Ycu s hp _ _ _ _ Rep Base Wide(Yv r)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
destruct(Y4k s t hp 32 32 4 rv M H ltac:(lia)Hi A ltac:(vm_compute;reflexivity)K C Run)
as(_ & top & End & Al & Size & New).
pose proof(Yafw s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
intro Link.
apply(YmT t en bs ltac:(now rewrite Fr)).
destruct(YmT u s bs eq_refl Link)as(h0 & item & P0 & Slot & R & W).
unfold Yo in P0;rewrite H in P0;injection P0 as <-.
exists top,item;split;[exact End|split].
- split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yj;rewrite Keep;[exact(proj2 Slot)|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact W].
apply(YpT t hp top item ltac:(lia)).
apply(Yed s t hp item R Dom Byte).
intros b len x Seg Cx.
destruct(proj1 R)as(Bi & _ & Si & Ri).
pose proof(Ycu s hp _ _ _ _ Ri Bi Si b len Seg).
apply Keep;unfold YA in Cx;lia.
Qed.
End QdCI.

Module Qc4H.
Import QYY QbTJ QaRd.
Import Qb4j Q7c.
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
Import QaA Qbb Qc4G Qas QT QoG QcD QbC Qaro Qg6 QAH QdCH QQ QdCI Qb4k Qc4E QcbN QbDz Q46 Qc4D QcbM QbrN QtA QJ Qac QG QbKD Qac4 QcbE Qatu QaO Qad QaT.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Open Scope N_scope.

Local Abbreviation body:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).

Theorem YjFq {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h regions old others Src bw ow ret:
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
let More:=YbJ8 y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
reached(Yh guestFn_merge_tx_into_block)x Yv7 y ->
Yhn y h regions bs tx arr old others ->YSx y h old others Src bs tx bw ow ->
Inv y ->Yd5 y bw ->w2n msg+176<=w2n packet ->
evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->
YcB y bs ->YcB z bs.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Gap Run Link.
pose proof Top as(Ptr & _).
pose proof Seed as(Cb & Co & _).
assert(Init:More(Yl y)).
{ pose proof(Y3s y(Yl y)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as Ly.
destruct(Y2O y h regions bs tx arr old others bw Top Cb)as(rb & I & Addr & Sz & Rb).
split;[exact Ly|split;[exact(conj Cb Co)|]].
destruct Ly as(G & hp & parts & records & zones & os & fs & ix & H & Dir & _ & _ & _ & _ & _ & Name & _ & _ & Ix & _).
assert(hp=h)by(change(Yo y hp)in H;unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst hp.
split;[exact(conj(Yg67 _ _ _ _ _ _ _ h ix G H Name Ix)(YFa y(Yl y)eq_refl))|].
split;[exact(Yhiy y(Yl y)_ _ _ _ _ eq_refl Dir)|split].
- intros q Q;unfold Yo in Q,H;rewrite H in Q;injection Q as <-;lia.
- split;[|intros;reflexivity].
rewrite <-Addr in Empty|-*;exact(proj1(YclR y h rb _ _ Rb Empty)). }
clear Ptr. set(J:=fun st=>More st /\YcB st bs).
assert(End:J(Yl z)).
{ refine(Ygou initial x y z h regions bs tx arr old others Src bw ow ret J(w2n h)
M At Ry Top Seed(conj Init(YmT y(Yl y)bs eq_refl Link))_ _ _ Run).
- intros w v(V & _)E _;injection E as <-.
exact(YgoE y(Yl w)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ V).
- intros u w en fin new b o key rv Mu(Start & Li)B0 O0;injection B0 as <-;injection O0 as <-.
intros Hp B T Alloc Frame Row Tab K V StoreRun Values.
destruct(YgoG y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)
Mu Gap Start Alloc Frame)as(Me & Before & Cells & Side & Old & Limit & Early).
assert(Key:YhJ en ow key).
{ change(YhJ(Yl en)ow key);rewrite Frame;exact Row. }
assert(ReadIx:YcB(Yl fin)bs).
{ apply(YmT fin(Yl fin)bs eq_refl).
refine(Yfwv en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Build_record_table 32 20 24 32)bw key new rv owns
ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me(proj1 Before)(proj2 Before)
ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)
ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])
Tab K V StoreRun ltac:(discriminate)_).
exact(YjET y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)
Mu Gap Start Alloc Frame(YmT(Yl u)u bs eq_refl Li)). }
assert(Step:w2n h<=w2n new /\More(Yl fin)).
{
destruct(YdZN en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv
Me Before(proj1 Cells)(proj2 Cells)Key Tab K V StoreRun)as(After & Same).
pose proof(YdBb en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv
Me Before Cells Key Tab K V StoreRun)as Rec.
destruct(Ygts y en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Build_record_table 32 20 24 32)bw key new rv(w2n h)owns
ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me(proj1 Before)(proj2 Before)
ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)
ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])
Tab K V StoreRun Side Old(proj2 After))as((SideT & TraceT) & OldT & Grow).
destruct Start as(_ & _ & _ & _ & Floor & Term & _).
pose proof(Floor new Hp)as Age.
pose proof After as(G & hp & _ & _ & _ & _ & _ & ix & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ix & _).
split;[exact Age|].
split;[exact(Y3s fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl After)|split;[exact Rec|split]].
- split;[|exact(YBD y fin(Yl fin)TraceT(YFa _ _ eq_refl))].
exact(Yc9E fin(Yl fin)bs tx msg fence first owns(w2n h)hp ix G H
ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix SideT eq_refl eq_refl eq_refl ltac:(intros;reflexivity)).
- split;[exact(YdcU y fin(Yl fin)hp hp dir(w2n h)
(YP _ _ _ _ StoreRun Me)H H(N.le_refl _)eq_refl eq_refl eq_refl ltac:(intros;reflexivity)OldT)|].
split;[|split].
+ destruct(proj1 Before)as(h0 & _ & _ & _ & Ptr & _).
intros q Q;exact(N.le_trans _ _ _(Limit h0 Ptr)(Grow h0 q Ptr Q)).
+ exact(Values _ Term Age).
+ intros a A;exact(eq_trans(Same a A)(Early a A)).
}
exact(conj(proj1 Step)(conj(proj2 Step)ReadIx)).
- intros st en fin hp os o1 dst o2 src rv Site Frame S D Peer Width Ready Tx Body Age(A & I).
split;[exact(YgoF initial y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ st en fin hp regions os o1 dst o2 src rv M Site Frame S D Peer Width Ready Tx Body Age A)|].
exact(Yje1 initial st en fin(Yl fin)hp regions bs tx arr os o1 dst o2 src rv
M Site Frame eq_refl S D Peer Width Ready Tx Body(YmT(Yl st)st bs eq_refl I)). }
exact(YmT(Yl z)z bs eq_refl(proj2 End)).
Qed.
End Qc4H.

Module QdCJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qbb Qas QY QT QU QbC QZ Qg6 QQ QuG QJ QbW QYP QaR Qaq QAh Qar QG Qatu QaO Qad Qbm QaT QeE Qcd Qcb.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Theorem YhOb {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached QG.entry_call initial union_body s ->
YZ s bs tx msg fence first owns ->YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
record_offset br<>72 ->YcB s bs ->YcB t bs.
Proof.
intros owns M At(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & CatalogB & _ & _ & Strong & _)Bin Tin Width D S ArgD ArgS Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Ybg s bs _ _ br Block Bin)as(pre & target & post & Old & ((Ddom & Dptr) & Dw & _)).
destruct(Ybg s tx _ _ tr Tx Tin)as(before & source & after & Fresh & ((_ & Sptr) & Sw & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
assert(Peer:List.In source(pre++tail))by(unfold tail;rewrite Fresh;repeat rewrite in_app_iff;cbn[List.In];tauto).
assert(NDold:List.NoDup(map Yv old)).
{ rewrite List.map_app in ND;apply List.NoDup_app_remove_r in ND.
rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND). }
rewrite Eq in Gr,ND.
destruct(YawH s bs _ _ br CatalogB Bin)as(q & I & (_ & Slot) & _).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya6 s hp hp q target(YaO s hp q Rq)Rt);congruence);subst q;clear I.
destruct(YeJY initial s t hp owns pre target tail source ret M At ltac:(congruence)ltac:(congruence)
Peer ltac:(congruence)ND Bounds Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).

intros Off(h0 & item & Entry & Slot & R & Size).
unfold Yo in Entry;rewrite Ptr in Entry;injection Entry as <-.
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block In)as(xs & r & ys & E & Sq & _).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Ir:List.In r(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;auto).
assert(Id:item=r).
{ apply(Ya6 s hp hp item r(proj1 R)(proj1(proj1 Gr r Ir))).
pose proof(proj2 Sq)as Q;pose proof(proj2 Slot)as V;cbn[YaC record_offset]in Q;congruence. }
subst item.
assert(Ne:Yv target<>Yv r).
{ refine(Yaqj s bs _ old Block NDold br YaC _ _ Bin In Off _ Sq).
split;[exact Ddom|congruence]. }
assert(Peers:List.In r(pre++tail)).
{ apply in_app_or in Ir as[I0|[I0|I0]];[apply in_or_app;auto|congruence|apply in_or_app;auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(L:YaM t hp r).
{ apply(Yed s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;auto|exact C]. }
assert(J:List.In r(pre++Ydt target arrays::tail)).
{ apply in_app_or in Peers;apply in_or_app;cbn[List.In];tauto. }
exists top,r;split;[exact P|split;[|exact(conj(conj(proj1(proj1 Group r J))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yj;rewrite(W bs 80 _ ltac:(left;left;left;left;auto));[exact(proj2 Slot)|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QdCJ.

Module Qc4I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QV1 Qbb QdCJ Qas QY QT QoG QbC Qaro Qg6 QQ Qaf QJ Qac Qar QG QaO Qbm QUs.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Theorem YbdY {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped initial ->reached QG.entry_call initial(YLO off)s ->List.In off[24;8;40;16;48] ->
Inv s ->evaluate(YLO off,s)=(None,t) ->YcB s bs ->YcB t bs.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(YaIu off Off)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[YaC]))by(apply in_or_app;auto).
destruct(Ybg s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(Ybg s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(Yavf s t off bs tx(Yv source)(Yv target)(YN _ _(proj1 M)_ _ At)
Bs Ts DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
pose proof(Y3s s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yj en bs(record_offset br)=Word(Yv target))
by(change(Yj(Yl en)bs(record_offset br)=Word(Yv target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yv source))
by(change(Yj(Yl en)tx(record_offset tr)=Word(Yv source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
intro Link.
assert(Ne:record_offset br<>72).
{ rewrite Bo;cbn[List.In]in Off;repeat destruct Off as[<-|Off];[discriminate|discriminate|discriminate|discriminate|discriminate|contradiction]. }
apply(YmT end_ t bs Exit).
exact(YhOb initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val
M Site Ge Ce Brow Tr Width De Se Dst Src Body Ne(YmT s en bs Entry Link)).
Qed.
End Qc4I.

Module QcvF.
Import QYY.
Import Qc4B.
Import Qad.
Import QayU.
Import Q46.
Import Q7c QcvE.
Import Qab.
Import QbH.
Import QbC Qix.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import panLang.
Import Qaro QWS QUs QKU Qbpa Qbs Qav Qbi QaB.

Import QoG QaZ Qbpe Qbz4 Qcvs QaA Qas.

 
Import QaO Qc4C Qc4F Qatu QtA QcD.
Import Qc4H Qc4I Qg6.
Theorem Ygoy {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
follows_route YaNZ(Yh guestFn_merge_tx_into_block)x Yv7 y ->
evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->
w2n msg+176<=w2n packet ->Inv x ->
Yhn x hp regions bs tx arr old others ->YSx x hp old others Src bs tx bw ow ->Yd5 x bw ->
(YcB x bs ->YcB z bs) /\
(exists bound,w2n hp<=w2n bound /\YaYo z bs dir bound /\forall top,Yo z top ->w2n bound<=w2n top) /\
Ybhk z bs arr /\Inv z /\Y2Q x z dir /\YKt x z /\forall a,YgB pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G0 T0 F0 Empty0.
pose proof At as At0;pose proof(Yd3 _ _ _ _ _ Route)as Ry.
pose proof(Yn _ _ _ _ _ _ At(Yd3 _ _ _ _ _ Route))as Site.
rewrite installed_union_order in At,Route;cbn[fold_right Y3c]in At,Route.
destruct Route as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & q3 & u3 & D3 & E3 & q4 & u4 & D4 & E4 & q5 & u5 & D5 & E5 & Q & <-).
cbn[descend]in D1;injection D1 as <-.
destruct(YKj initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1 & R1).
destruct(YaAP initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24
M A1 ltac:(cbn[List.In];tauto)G0 R1)as(G1 & K1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as <-.
destruct(YKj initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2 & R2).
destruct(YaAP initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8
M A2 ltac:(cbn[List.In];tauto)G1 R2)as(G2 & K2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as <-.
destruct(YKj initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3 & R3).
destruct(YaAP initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40
M A3 ltac:(cbn[List.In];tauto)G2 R3)as(G3 & K3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as <-.
destruct(YKj initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4 & R4).
destruct(YaAP initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16
M A4 ltac:(cbn[List.In];tauto)G3 R4)as(G4 & K4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as <-.
destruct(YKj initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5 & R5).
destruct(YaAP initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48
M A5 ltac:(cbn[List.In];tauto)G4 R5)as(G5 & K5).
destruct(Yc8u initial x u1 hp regions bs tx arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)Src bw ow
M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 Empty0 R1)as(h1 & o1 & L1 & T1 & F1 & Empty1).
destruct(Yc8u initial u1 u2 h1 regions bs tx arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)Src bw ow
M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 Empty1 R2)as(h2 & o2 & L2 & T2 & F2 & Empty2).
destruct(Yc8u initial u2 u3 h2 regions bs tx arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)Src bw ow
M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 Empty2 R3)as(h3 & o3 & L3 & T3 & F3 & Empty3).
destruct(Yc8u initial u3 u4 h3 regions bs tx arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)Src bw ow
M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 Empty3 R4)as(h4 & o4 & L4 & T4 & F4 & Empty4).
destruct(Yc8u initial u4 u5 h4 regions bs tx arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)Src bw ow
M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 Empty4 R5)as(h5 & o5 & L5 & T5 & F5 & Empty5).
split.
{ intro Index0.
pose proof(YbdY initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24
M A1 ltac:(cbn[List.In];tauto)G0 R1 Index0)as Index1.
pose proof(YbdY initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8
M A2 ltac:(cbn[List.In];tauto)G1 R2 Index1)as Index2.
pose proof(YbdY initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40
M A3 ltac:(cbn[List.In];tauto)G2 R3 Index2)as Index3.
pose proof(YbdY initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16
M A4 ltac:(cbn[List.In];tauto)G3 R4 Index3)as Index4.
pose proof(YbdY initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48
M A5 ltac:(cbn[List.In];tauto)G4 R5 Index4)as Index5.
exact(YjFq initial x u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h5 regions o5 others Src bw ow ret
M At0 Ry T5 F5 G5 Empty5 Room Run Index5). }
destruct(YjFp initial x u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h5 regions o5 others Src bw ow ret
M At0 Ry T5 F5 G5 Empty5 Room Run)as(Frontier & FinalBound & Band & Final & Carry & Trace & K).
split;[exists h5;split;[lia|exact(conj Frontier FinalBound)]|].
split;[exact Band|].
split;[exact Final|split].
{ intros area Areas0.
pose proof(YcOx initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24
M A1 ltac:(cbn[List.In];tauto)G0 R1 area Areas0)as Areas1.
pose proof(YcOx initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8
M A2 ltac:(cbn[List.In];tauto)G1 R2 area Areas1)as Areas2.
pose proof(YcOx initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40
M A3 ltac:(cbn[List.In];tauto)G2 R3 area Areas2)as Areas3.
pose proof(YcOx initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16
M A4 ltac:(cbn[List.In];tauto)G3 R4 area Areas3)as Areas4.
pose proof(YcOx initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48
M A5 ltac:(cbn[List.In];tauto)G4 R5 area Areas4)as Areas5.
exact(Carry area Areas5). }
split.
{
pose proof(YcOw initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24
M A1 ltac:(cbn[List.In];tauto)G0 R1)as O1.
pose proof(YcOw initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8
M A2 ltac:(cbn[List.In];tauto)G1 R2)as O2.
pose proof(YcOw initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40
M A3 ltac:(cbn[List.In];tauto)G2 R3)as O3.
pose proof(YcOw initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16
M A4 ltac:(cbn[List.In];tauto)G3 R4)as O4.
pose proof(YcOw initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48
M A5 ltac:(cbn[List.In];tauto)G4 R5)as O5.
exact(YBD x u1 z O1
(YBD u1 u2 z O2
(YBD u2 u3 z O3
(YBD u3 u4 z O4
(YBD u4 u5 z O5 Trace))))). }
intros a W;now rewrite(K a W),(K5 a W),(K4 a W),(K3 a W),(K2 a W),(K1 a W).
Qed.

Theorem Ygox {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
follows_route YaNZ(Yh guestFn_merge_tx_into_block)x Yv7 y ->
evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->
w2n msg+176<=w2n packet ->Inv x ->
Yhn x hp regions bs tx arr old others ->YSx x hp old others Src bs tx bw ow ->Yd5 x bw ->
(YcB x bs ->YcB z bs) /\
Inv z /\Y2Q x z dir /\YKt x z /\forall a,YgB pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G T Seed Empty.
destruct(Ygoy initial x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow
M At Route Run Room G T Seed Empty)as(Index & _ & _ & Rest).
exact(conj Index Rest).
Qed.
End QcvF.

Module QahL.
Import QYY.
Import Q7c QcvE.
Import QKU.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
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
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

Import QtA Qeu QNj QPz QgA Qaz.

Import QaTi QajG Qr3 QrX Qb4c QqW.

Import QMQ Qatu QbKD QtB Qayq QcD.

Import Qb4d QbDy QaR QEb QwS Qix Qk2 Qad.

Definition merge_records(bs tx b:word 64)(n:N):=(b=bs /\n=80) \/ (b=tx /\n=72).

Import QazM Qyv QsV Qzi Qagz QbW Qa4.
Import QbYN Qbxh Qi4.
Import Qes QcvF Qaro QaA QbC Qas QfG Qix.
Import Qg6.
Import QfR.
Definition merge_protected(bs tx:word 64)(extra:word 64->N->Prop) (b:word 64)k:=
merge_records bs tx b k \/ (b=n2w 88 /\k=w2n bs+80-88) \/extra b k.

Import QAh.
Theorem Yb3I {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(extra:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet) ->
Ydc s bs tx buf arr msg owns X ->
YTX s bs tx sources ->
Ylr s bs bo buf(Ydu sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YeL s bs arr ->YbT s tx ->
Yia s tx hp0 outer sources ->YhU s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd5 s bw) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
YZ s bs tx msg fence first extra ->
(forall r,List.In r sources ->Yas r=32 ->Yat extra r) ->
(forall p k,extra p k ->w2n msg+176<=w2n p ->
YxM s bs pl rows n bo arr tx log buf cell dir floor p k ->
YxM z bs pl rows n bo arr tx log buf cell dir floor p k) /\
(exists region:word 64->N->Prop,(forall b k,merge_protected bs tx extra b k ->region b k) /\
Yb0 region s z /\YdGk z region bs tx arr) /\
YeL z bs arr /\Yb0(YBh bs arr)s z /\
(YcB s bs ->YcB z bs) /\
YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)z /\
Y2Q s z dir /\YKt s z /\forall a,YgB pl bo a ->memory z a=memory s a.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep.
destruct(YTm s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)
as(origin & registry & reg & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & Name & Size & (Live & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End & _ & ReadApart & _).
pose proof(YYu s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
pose proof(YQ4 s bs tx msg fence first owns(fun _ _=>False)extra
(Yd8 s bs tx msg fence first(fun b k=>owns b k \/False)owns(proj1 Reg)ltac:(intros b k[J|J];[exact J|contradiction]))Extra)as Combined.
destruct Reg as(_ & top & parts & records & zones & os & fs & ix & Pt & _ & Os & _ & Gr & Strong & _).
pose proof Combined as(hp & old & fresh & warm & H & A & Max & BL & _ & _ & _ & _ & Bs & Ts & Old & Fresh & _ & Group & ND & Bounds).
assert(Eh:hpt=hp)by(unfold Yo in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold Yo in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(Yr0 s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->Yay s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
set(Rgn:=merge_protected bs tx extra).
assert(Inc:forall b k,Rgn b k ->owns b k \/False \/extra b k).
{ intros b k[[(-> & ->)|(-> & ->)]|[(-> & ->)|J]];[now left|now left| |now right;right].
left;left;left;left;right;right;right;right;right;split;reflexivity. }
assert(Avoid:forall r,List.In r(old++fresh) ->Yat(Ydu sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1 & o2 & B1 & B2 & ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(Ya6 s hp hp r' row(proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(YaO s hp row ReadyRow)).
destruct Br as((_ & S1) & _);destruct SlotRow as(_ & S2);change(Yj s bs 72=panSem.Word(Yv r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->Ybb s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(Ye9X s bs tx sources hp o1 fresh St B1 Fresh R1)as Gap.
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:YcS s hp(fun b k=>Rgn b k \/Ydu sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G & Apart).
split;[exact G|intros b k c l[O|S];[exact(Apart b k c l(Inc b k O))|exact(Avoid r I b k c l S)]].
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map Yv(old++fresh))).
{ rewrite map_app in ND;exact(proj1(YNg _ _ ND)). }
assert(Src:forall r,List.In r sources ->Yas r=32 ->Ybb s hp r /\w2n tx+72<=w2n(Yv r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B & Key & Str & Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min & Ak & An & Ao & _ & Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Away:forall r,List.In r sources ->Yas r=32 ->Yat Rgn r).
{ intros r I W b k c l J Seg.
destruct(Src r I W)as(Ready & Lo).
pose proof(Ytj s hp r c l Ready Seg).
destruct J as[[(-> & ->)|(-> & ->)]|[(-> & ->)|E]].
- left;lia.
- left;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Sep r I W b k c l E Seg). }
destruct(YdGt s hp Rgn bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U
(fun b k O=>Bounds b k(Inc b k O))K L T(or_introl(or_introl(conj eq_refl eq_refl)))(or_introl(or_intror(conj eq_refl eq_refl)))
Rows Fields Src Pair Away)as(others & Top & Cover).
destruct(YeI8 s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw & Seed).
destruct(YbKb s z ret Run)as(y & Route & Tail).
destruct(YdGu initial s y hp _ bs tx arr old others _ bw _ M At Route
(Yfev s hp _ bs tx arr old others Top)Seed z ret Tail)as(EndRows & Words & Final & Zero).
 
split.
{ intros p k J LowP GapP.
pose proof(Bounds p k(or_intror(or_intror J)))as(_ & _ & Below).
set(last:=n2w(w2n p+k):word 64).
assert(Len:w2n last-w2n p=k)by(unfold last;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt hp);lia);lia).
assert(Tables:YZ s bs tx msg fence first
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)p last)).
{ refine(Yd8 s bs tx msg fence first _ _ Combined _).
intros a l[Q|[-> ->]];[left;now left|rewrite Len;right;now right]. }
rewrite <-Len in GapP|-*.
exact(proj2(proj1(proj2(Ygox initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first p last ret
hp Rgn old others(YfM sources)bw(Yv outer)
M At Route Tail LowP(conj Tables GapP)Top Seed(Empty bw(proj1 Seed)))))). }
split;[exists(fun b k=>Rgn b k \/YBh bs arr b k);exact(conj(fun b k J=>or_introl J)(conj Words Final))|].
split;[exact EndRows|split;[intros b k a G C;exact(Words b k a(or_intror G)C)|]].
exact(Ygox initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret
hp Rgn old others(YfM sources)bw(Yv outer)
M At Route Tail Room Begin Top Seed(Empty bw(proj1 Seed))).
Qed.
End QahL.

Module Qnw.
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
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qn8 QPc QOK QdU Qbx QcX.

Definition YI5(s:S)dir:=
exists hp parts records zones index,
YcF s hp dir parts records zones /\
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) /\
Yay s hp index /\
forall ws item,YaA s ws item ->forall b len,
Yea s hp dir parts records zones b len \/YV index b len ->
forall c k,YV item c k ->YS b len c k.

 
Lemma YbkB(s:S)ws bs pl msg X item:
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
YgI s ws bs pl msg X item ->
forall w q,YaA s w q ->q=item.
Proof.
intros Name(_ & _ & (_ & Slot) & _ & _ & (h & Ready) & _)
w q(hp & _ & _ & _ & _ & W & (_ & Ptr) & _ & _ & R).
rewrite Name in W;injection W as <-.
refine(Ya6 s hp h q item(YaO _ _ _ R)
(YaO _ _ _ Ready)_).
rewrite Slot in Ptr;now injection Ptr.
Qed.

Theorem Yk2f(mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
YUY mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
YI5 s dir.
Proof.
intros(_ & ws & item & W & Data & Peer & _ & _ & hp & parts & records & zones & old & fresh & index &
H & Dir & _ & _ & _ & _ & _ & Name & _ & Start & Ready & _ & _ & _ & Floor & _ & _ &
(_ & _ & Protect) & _)Keys Low Above.
pose proof Dir as(_ & _ & _ & _ & _ & Lists).
exists hp,parts,records,zones,index;refine(conj Dir(conj Name(conj Ready _))).
intros w q Live b len Read c k Seg.
pose proof(YbkB s ws bs pl msg X item(eq_trans Keys W)Data w q Live)as ->.
pose proof Data as(_ & _ & _ & _ & _ & _ & Loc & _).
destruct(Loc c k Seg)as[(_ & Small)|High].
- right;destruct Read as[P|I].
+ pose proof(Yun s hp dir _ _ _ floor Lists Floor b len P);lia.
+ pose proof(Yc1 s hp index b len Ready I);lia.
- destruct Read as[P|I].
+ destruct(Protect c k(conj Seg High))as(Cover & Rows & Zones).
exact(YA7 s hp dir parts records zones c k Lists Cover Rows Zones b len P).
+ exact(proj2(Peer c k(conj Seg High))hp index H Name Ready b len I).
Qed.

Lemma layout_same(s t:S)dir:
Yl t=Yl s ->YI5 s dir ->YI5 t dir.
Proof.
intros E(h & ps & rs & zs & ix & Dir & N & R & Gap).
exists h,ps,rs,zs,ix;split;[exact(Yty s t h dir ps rs zs E Dir)|].
change(FLOOKUP(globals(Yl t))(Yae false)=Some(ValWord(Yv ix)) /\
Yay(Yl t)h ix /\
forall ws item,YaA(Yl t)ws item ->forall b len,
Yea(Yl t)h dir ps rs zs b len \/YV ix b len ->
forall c k,YV item c k ->YS b len c k).
rewrite E;exact(conj N(conj R Gap)).
Qed.
End Qnw.

Module Q0S.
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
Import QcH QOK QbM Qac Qnw QN Qaq Qar Qad.
Import QbW Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YatW(s:S) (bs:word 64) :=
exists hp ix,Yo s hp /\
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) /\
Yay s hp ix /\
forall w q,YaA s w q ->forall b len c k,
YV ix b len ->YV q c k ->w2n bs<w2n c+k ->
YS b len c k.

Theorem Yk2G(mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
YUY mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->
YatW s bs.
Proof.
intros(_ & ws & item & W & Data & Peer & _ & _ & hp & parts & records & zones & old & fresh & index &
H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & (_ & ix & Key & _ & Ready & _) & _) & _)Keys.
exists hp,ix;split;[exact H|split;[exact Key|split;[exact Ready|]]].
intros w q Live b len c k I Seg Above.
pose proof(YbkB s ws bs pl msg X item(eq_trans Keys W)Data w q Live)as ->.
pose proof Data as(_ & _ & _ & _ & _ & _ & Loc & _).
destruct(Loc c k Seg)as[(_ & Small)|High];[lia|].
apply(proj1(Peer c k(conj Seg High))b len);right.
exists hp,ix;auto.
Qed.

Lemma Yhbv(s t:S)bs:
Yl t=Yl s ->YatW s bs ->YatW t bs.
Proof.
intro Frame;change(YatW(Yl s)bs ->YatW(Yl t)bs).
now rewrite Frame.
Qed.
End Q0S.

Module QZl.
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
Import QcH Qf3 QE4 QbM QY Qac QbW Q0S QaR QN Qaq Qar QwS Qad Qa4 Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YEi(s:S) (bs:word 64) :=
exists ix,FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) /\
YAQ s(Yv ix)=ix /\
forall w q,YaA s w q ->forall b len c k,
YV ix b len ->YV q c k ->w2n bs<w2n c+k ->
YS b len c k.

Lemma Yhbt(s t:S)bs:
Yl t=Yl s ->YEi s bs ->YEi t bs.
Proof.
intro Frame;change(YEi(Yl s)bs ->YEi(Yl t)bs).
now rewrite Frame.
Qed.

Lemma Yllx(s:S)bs:
YatW s bs ->YEi s bs.
Proof.
intros(h & ix & H & Name & Ready & Apart).
exists ix;exact(conj Name(conj(Yqh s h ix(YaO s h ix Ready))Apart)).
Qed.

Lemma Yhbu(s t:S)bs ws item:
YEi s bs ->YaA s ws item ->YaA t ws item ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
(forall tab,FLOOKUP(globals s)(Yae true)=Some(ValWord tab) ->
forall i,i<=80 ->Yj t tab i=Yj s tab i) ->
YEi t bs.
Proof.
intros(ix & Name & Read & Apart)Before After Key Keep.
exists ix;split;[now rewrite Key|split].
- rewrite <-Read at 2;unfold YAQ,YMC.
now rewrite !Keep by(first[exact Name|lia]).
- intros w q Q;destruct(live_cache_unique t ws item w q After Q)as(-> & ->).
exact(Apart ws item Before).
Qed.

Lemma YcCz(s:S)bs tx msg fence first owns buf arr hp ix:
YZ s bs tx msg fence first owns ->
YjJ s bs tx buf arr ->Yl6 s msg ->
Yo s hp ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->
YZ s bs tx msg fence first(YV ix).
Proof.
intros(h & old & fresh & warm & H & Al & Cap & B & T & F & M & End & Bs & Ts & Bl & Tr & W & Group & ND & Bounds)
Protected Headers Ptr Key Ready.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Protected hp old fresh ix Ptr Bl Tr
(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))Key Ready)as(_ & Lower & _).
destruct(Headers hp ix Ptr Key Ready)as(_ & _ & Upper).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;pose proof(proj1(proj1 Group r I))as R;split;[exact R|].
apply YCx;apply in_app_or in I as[L|U].
+ intros b len c k Seg;apply(Lower b len c k);right;right;exists r;auto.
+ exact(Upper warm r W U R).
- destruct Ready as(Base & Width & Stride & Contents).
exact(YgU _ _ _ _ _ _ Contents Base Stride).
Qed.
End QZl.

Module QRF.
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
Import alignment.
Import Quz QY QT Qr3 QnD QQ QahL QbDy QMQ QtA Qbxh QJ Qac Qim Qayq QN QlE Qar QG QbKD Qi4 QtB QajG Qatu QaO Qa4 Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

 
Definition Ys0 {F}(s:state 64 F)hp bs(tx:word 64)old others:=
forall bw,Yj s bs 32=panSem.Word bw ->
YgQ s bw(n2w 20*n2w 8)%w
(fun v=>YJw s hp others v /\w2n v<w2n tx) /\
(forall r,List.In r old ->Yv r=bw ->YCd s r).

Theorem Ydzn {F}(s:state 64 F)hp owns bs tx arr old others hp0 outer sources:
Yhn s hp owns bs tx arr old others ->
Yia s tx hp0 outer sources ->
(forall v,YfM sources v ->YZy others v) ->
Ys0 s hp bs tx old others ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
w2n tx<=w2n(Yv outer) ->
exists bw,YSx s hp old others(YfM sources)bs tx bw(Yv outer).
Proof.
intros(_ & _ & _ & _ & _ & Old & Fresh & Ready & _ & ND & _)
(_ & (_ & Slot) & R & Terminals)Members Prior Floor Bound.
destruct(Yz6 _ _ _ Old(Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br & InB & (_ & B) & _).
change(Yj s bs 32=panSem.Word(Yv br))in B.
destruct(Fresh(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(tr & InT & (_ & T) & Width & _).
change(Yj s tx 32=panSem.Word(Yv tr))in T.
change(Yas tr=20)in Width.
rewrite Slot in T;injection T as E.
exists(Yv br);split;[exact B|split;[exact Slot|split]].
- intros v V;pose proof(Members v V)as M;split;[exact M|].
destruct M as(q & I & Addr & W);intro Eq.
assert(Same:q=tr)by(exact(Yctl _ q tr ND(in_or_app _ _ _(or_intror I))
(in_or_app _ _ _(or_intror InT))(eq_trans Addr(eq_trans Eq E)))).
subst q;lia.
- destruct(Prior _ B)as(Entries & Links).
split.
+ refine(YaIZ s _ _ _ _ _ Entries).
intros v(Here & Early);split;[exact Here|split;[|intro Eq;rewrite Eq in Early;lia]].
intros(q & I & Addr & _);specialize(Floor q I);rewrite Addr in Floor;lia.
+ split;[|exact Links].
exact(YdAh s hp0 outer sources(proj1 R)
(YaBL s hp0 outer sources R Terminals)).
Qed.

Theorem Yf7W {F}(initial s z:state 64 F)ret hp owns bs tx arr old others hp0 outer sources:
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
Yhn s hp owns bs tx arr old others ->
Yia s tx hp0 outer sources ->
(forall v,YfM sources v ->YZy others v) ->
Ys0 s hp bs tx old others ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
w2n tx<=w2n(Yv outer) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
Yb0 owns s z /\YdGk z owns bs tx arr.
Proof.
intros M At Top Directory Members Prior Floor Bound Run.
destruct(Ydzn s hp owns bs tx arr old others hp0 outer sources
Top Directory Members Prior Floor Bound)as(bw & Seed).
destruct(YbKb s z ret Run)as(y & Route & Tail).
destruct(YdGu initial s y hp owns bs tx arr old others _ bw _ M At Route
Top Seed z ret Tail)as(_ & Words & Final & _).
exact(conj Words Final).
Qed.

 
Theorem YgGg {F}(initial s z:state 64 F)ret hp owns bs tx arr old others Src bw ow:
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
Yhn s hp owns bs tx arr old others ->YSx s hp old others Src bs tx bw ow ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists h rows peers,Yhn z h owns bs tx arr rows peers /\
forall later:word 64,w2n h<=w2n later ->Ys0 z h bs later rows peers.
Proof.
intros M At Top Seed Run.
destruct(YbKb s z ret Run)as(y & Route & Tail).
destruct(YjFD initial s y hp owns bs tx arr old others Src bw ow
M At Route Top Seed z ret Tail)as(h & rows & peers & src & b & o & Final & Slot & Entries & Links).
exists h,rows,peers;split;[exact Final|].
intros later Limit tab Name;rewrite Slot in Name;injection Name as <-.
split;[|exact Links].
refine(YaIZ z _ _ _ _ _ Entries).
intros v(Here & _);split;[exact Here|].
destruct Here as(r & I & Addr & Width & Base & Key & Stride & Contents).
destruct(YgU z h(Yv r) (Yas r) (table_stride r)
(table_arrays_at r)Contents Base Stride(Yv r)88
(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
rewrite Addr in End;lia.
Qed.
End QRF.

Module Q3d.
Import QlE Qa9.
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
Import QRF QY Qa4 Qac4 QaBw Qar QnD Qim QajG Qi4 QZ Qaq QcD QN QT.
Open Scope N_scope.

Import QayU QtA QaO QMQ Qbx Qbb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ya3N(sys:S)bs(low:word 64):=
exists bw,Yj sys bs 32=panSem.Word bw /\
YgQ sys bw(n2w 20*n2w 8)%w(fun v=>w2n low<=w2n v).

 
Lemma YiuM(z sys:S)h oldOwn bs oldTx arr previous prior dir bound low:
Yhn z h oldOwn bs oldTx arr previous prior ->
YaYo z bs dir bound ->w2n low<=w2n bound ->
Yj sys bs 32=Yj z bs 32 ->memaddrs sys=memaddrs z ->
(forall r,List.In r previous ->Yj z bs 32=panSem.Word(Yv r) ->
Yb0(YV r)z sys) ->
Ya3N sys bs low.
Proof.
intros(_ & _ & _ & _ & _ & Rows & _ & Good & _) (_ & bw & Slot & Terms)Age Eq Dom Keep.
destruct(Yz6 _ _ _ Rows(Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br & Ib & (_ & Field) & _).
change(Yj z bs 32=panSem.Word(Yv br))in Field.
rewrite Field in Slot;injection Slot as <-.
exists(Yv br);split;[exact(eq_trans Eq Field)|].
refine(YaIZ sys _ _ _ _ _
(Y59 z sys h br _ _(Good br Ib)Terms Dom(Keep br Ib Field))).
intros v Above;exact(N.le_trans _ _ _ Age Above).
Qed.
End Q3d.

Module QYJ.
Import QAk.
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
Import QaA Qbx QcH QE4 QbM Qew Qas Qyv QY QT Qah QcD QbC QZ Qagz QQ QahL Qaf QJ QZl Q0S Qzi Qix QN Qaq Qar QG QazM Qaz QsV QwS QtB QrX QqW Qabe Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Q3d QayU Qn8 QnP QpL Qxh QwY Qad.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition Ydi6(sys:S)bs pl(arr:word 64)buf item registry regions :=
exists(last:S)origin hp packet X ws msg,
Yfd X origin last hp registry regions packet /\
YgI last ws bs pl msg X item /\
X(n2w 88)(w2n arr+128-88) /\X buf 64 /\
named_storage_index_covered last X /\Yq0 last sys /\
Ya3N sys bs hp /\
(forall top,Yo sys top ->w2n hp<=w2n top).

Theorem YhC5(last sys:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item:
Ykf last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
Ydc last bs tx buf arr msg owns X ->
YgI last ws bs pl msg X item ->
Yq0 last sys ->
(forall h,Yo last h ->Ya3N sys bs h) ->
(forall h top,Yo last h ->Yo sys top ->w2n h<=w2n top) ->
exists registry regions hp,Yo last hp /\YiX last hp dir registry regions X /\
Ydi6 sys bs pl arr buf item registry regions.
Proof.
intros((Runtime & hp & parts & records & zones & old & fresh & index & A & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & (origin & registry & regions & Group & Accounts & Private) & Named) & IX) & Covered & _)
(_ & Buffer & Prefix & _)Data Back Floor Grow.
exists registry,regions,hp;split;[exact A|split;[exact Accounts|]].
exists last,origin,hp,packet,X,ws,msg.
exact(conj Group(conj Data(conj Prefix(conj Buffer(conj Covered(conj Back(conj(Floor hp A)
(fun top=>Grow hp top A)))))))).
Qed.
End QYJ.

Module Qahu.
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
Import QaA Qbx QcH QE4 QbM Qew Qas Qyv QY QT Qah QcD QbC QZ Qagz QQ QahL Qaf QJ QZl Q0S Qzi Qix QN Qaq Qar QG QazM Qaz QsV QwS QtB QrX QqW Qabe Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Example storage_header_checks:
forallb(Qah.entry_ok(Yae true)YgW)(functions guestAst)=true /\
keeps_key(Yae true)YgW(Yh guestFn_merge_tx_into_block)=true /\
keeps_key(Yae true)YgW Yon=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qxh QbW Qcb.
 
Definition YaZI(s t:state 64 HostMemory.HostMemory):=
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) /\
forall tab,FLOOKUP(globals s)(Yae true)=Some(ValWord tab) ->
forall i,i<=80 ->Yj t tab i=Yj s tab i.

Lemma Yg0s(s t:state 64 HostMemory.HostMemory)bs:
YatW s bs ->YaZI s t ->Yq0 s t.
Proof.
intros(h & ix & Ptr & Name & Live & _) (Key & Keep)top q _ Named Ready.
rewrite Key,Name in Named;injection Named as Eq.
assert(Read:YAQ t(Yv ix)=ix).
{ rewrite <-(Yqh s h ix(YaO s h ix Live))at 2.
unfold YAQ,YMC.
now rewrite !Keep by(first[exact Name|lia]). }
rewrite Eq,(Yqh t top q(YaO t top q Ready))in Read.
subst q;exists h;auto.
Qed.

Lemma Yb9Z(s t u:state 64 HostMemory.HostMemory):
YaZI s t ->YaZI t u ->YaZI s u.
Proof.
intros(A & B)(C & D);split;[exact(eq_trans C A)|].
intros tab Name i L;exact(eq_trans(D tab(eq_trans A Name)i L)(B tab Name i L)).
Qed.

Theorem YgoN(initial s z:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet) ->
Ydc s bs tx buf arr msg owns X ->
YTX s bs tx sources ->
Ylr s bs bo buf(Ydu sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YeL s bs arr ->YbT s tx ->
Yia s tx hp0 outer sources ->YhU s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd5 s bw) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
YjJ s bs tx buf arr ->Yl6 s msg ->YaZI s z.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers.
destruct(YTm s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)
as(origin & registry & reg & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & Name & Size & (Live & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End & _ & ReadApart & Apart).
pose proof(YcCz s bs tx msg fence first owns buf arr hpt st(proj1 Reg)
Protected Headers Ht Name Live)as Reserve.
assert(Sep:forall r,List.In r sources ->Yas r=32 ->Yat(YV st)r).
{ intros r I Width;apply YCx;intros b k c l Seg.
apply(Apart b k c l);exists r;auto. }
destruct(Yb3I initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
(YV st)Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep)
as(_ & (region & Inc & Keep & _) & _).
destruct storage_header_checks as(Closed & Check & _).
split;[exact(Yao _ _ Closed(Yh guestFn_merge_tx_into_block,s)(YN _ _(proj1 M)_ _ At)Check _ z Run)|].
intros tab Named i I;rewrite Name in Named;injection Named as <-.
unfold Yj;apply(Keep(Yv st)88 _(Inc _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))).
pose proof(Yc1 s hpt st _ _ Live(or_introl(conj eq_refl eq_refl)))as(_ & Bound).
unfold YA;rewrite Yq by(pose proof(w2n_lt hpt);lia);lia.
Qed.

Import QU Qad QaPj Qdw Qai QaB QbW Qcb.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem YjFO(initial s z:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet) ->
Ydc s bs tx buf arr msg owns X ->
YTX s bs tx sources ->
Ylr s bs bo buf(Ydu sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YeL s bs arr ->YbT s tx ->
Yia s tx hp0 outer sources ->YhU s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd5 s bw) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
YjJ s bs tx buf arr ->Yl6 s msg ->YatW s bs ->
forall ws item,YaA s ws item ->YaA z ws item ->YEi z bs.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers Seed ws item LiveS LiveZ.
destruct(YgoN initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers)as(Key & Keep).
exact(Yhbu s z bs ws item(Yllx s bs Seed)LiveS LiveZ Key Keep).
Qed.

Theorem Ygnk(start s t:S)lower packet hp rv:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start Yon s ->
Ya s(strlit "out")packet ->Yo s hp ->YsP hp ->
evaluate(Yon,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n packet+96<=w2n hp ->
(forall tab,FLOOKUP(globals t)(Yae true)=Some(ValWord tab) ->
w2n tab+88<=w2n packet) ->YaZI s t.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Fit Early.
destruct(YaLr start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut)
as(_ & _ & _ & _ & _ & _ & _ & Write).
destruct storage_header_checks as(Closed & _ & Check).
pose proof(Yao _ _ Closed(Yon,s)(YN _ _(proj1 M)_ _ Site)Check _ t Run)as Eq.
split;[exact Eq|].
intros tab Named i I;specialize(Early tab(eq_trans Eq Named)).
unfold Yj;apply Write.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem YjCL(start s t:S)lower packet hp rv bs ws item:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start Yon s ->
Ya s(strlit "out")packet ->Yo s hp ->YsP hp ->
evaluate(Yon,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n packet+96<=w2n hp ->
YEi s bs ->YaA s ws item ->YaA t ws item ->
(forall tab,FLOOKUP(globals t)(Yae true)=Some(ValWord tab) ->
w2n tab+88<=w2n packet) ->YEi t bs.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Fit Seed Old New Early.
destruct(Ygnk start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut Fit Early)as(Key & Keep).
exact(Yhbu s t bs ws item Seed Old New Key Keep).
Qed.

Lemma YayK(s:S)bs(buf:word 64):
YEi s bs ->w2n bs<=w2n buf ->
forall v prev,YaA s v prev ->forall h ix,Yo s h ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->
Yay s h ix ->forall b len c k,YV ix b len ->YV prev c k ->
w2n buf+64<=w2n c ->YS b len c k.
Proof.
intros(q & Name & Read & Apart)Low v prev Live h ix Ptr Key I b len c k Seg Cache High.
rewrite Name in Key;injection Key as Same.
rewrite Same,(Yqh s h ix(YaO s h ix I))in Read.
subst ix;exact(Apart v prev Live b len c k Seg Cache ltac:(lia)).
Qed.
End Qahu.

Module QYS.
Import QE4.
Import QYY.
Import Qac.
Import QAk.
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
Import QaA Qbx QcH QE4 QbM Qew Qas Qyv QY QT Qah QcD QbC QZ Qagz QQ QahL Qaf QJ QZl Q0S Qzi Qix QN Qaq Qar QG QazM Qaz QsV QwS QtB QrX QqW Qabe Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Q3d QayU Qn8 QnP QpL Qxh QwY Qad.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QYJ Qahu QtA Qa4 Q0S.

Lemma Yc7J(s t:S):
Yl t=Yl s ->YaZI s t.
Proof.
intros Frame;split.
- now change(FLOOKUP(globals(Yl t))(Yae true)=
FLOOKUP(globals(Yl s))(Yae true));rewrite Frame.
- intros tab Name i L;exact(f_equal(fun x=>Yj x tab i)Frame).
Qed.

 
Theorem YhC2(last en z mark sys:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item h oldOwn previous prior:
Ykf last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
Ydc last bs tx buf arr msg owns X ->
YgI last ws bs pl msg X item ->
YatW last bs ->
Yl en=Yl last ->YaZI en z ->
Yl mark=Yl z ->YaZI mark sys ->
Yhn z h oldOwn bs tx arr previous prior ->oldOwn packet 96 ->
w2n bs+80<=w2n packet ->
(exists bound,YaYo z bs dir bound /\w2n bound<=w2n h /\
forall start,Yo en start ->w2n start<=w2n bound) ->
(forall top,Yo sys top ->w2n h<=w2n top) ->
memaddrs sys=memaddrs z ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
(forall p,Yo last p ->Ya3N sys bs p) /\
exists registry regions hp,Yo last hp /\YiX last hp dir registry regions X /\
Ydi6 sys bs pl arr buf item registry regions.
Proof.
intros Loop Work Data Layout E Merge Exit Mark Top Packet Low(bound & Front & LimitH & Age)End Dom Write.
pose proof(Yb9Z last en sys(Yc7J last en E)
(Yb9Z en z sys Merge(Yb9Z z mark sys(Yc7J z mark Exit)Mark)))as Identity.
assert(Entry:forall p,Yo last p ->Yo en p).
{ intros p P;change(Yo(Yl en)p);now rewrite E. }
enough(forall p,Yo last p ->Ya3N sys bs p)as Floors.
{ split;[exact Floors|].
refine(YhC5 last sys bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item
Loop Work Data(Yg0s last sys bs Layout Identity)Floors
(fun p t P T=>N.le_trans _ _ _(N.le_trans _ _ _(Age p(Entry p P))LimitH)(End t T))). }
intros p P.
pose proof Top as(_ & _ & _ & _ & _ & _ & _ & Ready & (Group & _) & _ & _ & Bounds & _).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h)as Cap.
refine(YiuM z sys h oldOwn bs tx arr previous prior dir bound p Top Front
(Age p(Entry p P))_ Dom _).
- unfold Yj;apply Write.
+ rewrite Yq by lia;lia.
+ intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- intros r I Slot b len a Seg Cell.
pose proof(proj2(Yc1 z h r b len(Ready r I)Seg))as Fit.
pose proof(proj2(Group r(in_or_app _ _ _(or_introl I)))packet 96 b len Packet Seg)as Away.
unfold YA in Cell;unfold YS in Away.
apply Write;[lia|]. intros ->;rewrite Yq in Cell by lia;lia.
Qed.

Import QbC QaR Qg6.
 
Definition YeX4(sys:S)bs arr buf item :=
exists(initial last en z finish:S)ret pl rows n bo tx log cell dir floor packet stop msg fence first hp0 outer sources X ws h,
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial /\reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)en /\
Yl en=Yl last /\evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) /\
Ykf last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
Ydc last bs tx buf arr msg owns X /\YgI last ws bs pl msg X item /\
YhU last hp0 sources X /\Yia last tx hp0 outer sources /\
YTX last bs tx sources /\Ylr last bs bo buf(Ydu sources) /\
YjJ last bs tx buf arr /\YeL last bs arr /\YbT en tx /\
w2n msg+176<=w2n packet /\96<=w2n stop-w2n packet /\w2n bs<=w2n arr+128 /\w2n arr+128<=floor /\
88<=w2n bs /\w2n bs+80<=w2n bo /\w2n bo+72<=dimword 64 /\
88<=w2n(YE bs) /\w2n(YE bs)+24<=w2n arr+128 /\w2n arr+128<=w2n tx /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) /\
(forall r,List.In r sources ->Yas r=32 ->w2n packet+96<=w2n(Yv r)) /\
(forall bw,Yj last bs 32=panSem.Word bw ->Yd5 last bw) /\
Yl sys=Yl finish /\Yo z h /\YKt last finish /\
YatW last bs /\Yl6 last msg /\YaZI last finish /\
FLOOKUP(globals finish)(strlit "bal_accounts")=Some(ValWord dir) /\
(forall p,Yo last p ->Ya3N finish bs p /\ w2n p<=w2n h) /\
(forall top,Yo finish top ->w2n h<=w2n top) /\
memaddrs finish=memaddrs z /\be finish=be z /\
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory finish a=memory z a).

 
Definition YdLZ(mark:S)bs arr(packet:word 64)buf :=
forall sys h,Yo mark h ->YaZI mark sys ->YKt mark sys ->
FLOOKUP(globals sys)(strlit "bal_accounts")=FLOOKUP(globals mark)(strlit "bal_accounts") ->
(forall top,Yo sys top ->w2n h<=w2n top) ->
memaddrs sys=memaddrs mark ->be sys=be mark ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory mark a) ->
forall ws item,YaA mark ws item ->
(exists pl registry regions,Ydi6 sys bs pl arr buf item registry regions) /\
YeX4 sys bs arr buf item.

Definition Ydqg(sys:S)bs arr buf :=
forall ws item,YaA sys ws item ->
(exists pl registry regions,Ydi6 sys bs pl arr buf item registry regions) /\
YeX4 sys bs arr buf item.

Definition YcHE(keys sys:S)bs arr :=
YEi sys bs /\
forall buf,FLOOKUP(globals keys)Ybz=Some(ValWord buf) ->
Ydqg sys bs arr buf.

Lemma YikE(s t:S)bs arr buf:
Yl t=Yl s ->Ydqg s bs arr buf ->Ydqg t bs arr buf.
Proof.
intros Frame Old ws item Live.
assert(L:YaA s ws item)by(change(YaA(Yl t)ws item)in Live;now rewrite Frame in Live).
destruct(Old ws item L)as(Weak & Trace).
split.
2:{ destruct Trace as(initial & last & en & z & finish & ret & pl0 & rows & n & bo & tx & log & cell & dir & floor & packet & stop & msg & fence & first & hp0 & outer & sources & X & world & h & Facts).
exists initial,last,en,z,finish,ret,pl0,rows,n,bo,tx,log,cell,dir,floor,packet,stop,msg,fence,first,hp0,outer,sources,X,world,h.
cbv zeta in Facts |- *.
now rewrite Frame. }
destruct Weak as(pl & registry & regions & last & origin & hp & packet & X & w & msg &
Group & Data & Prefix & Buffer & Covered & Back & Floor & Grow).
exists pl,registry,regions,last,origin,hp,packet,X,w,msg.
refine(conj Group(conj Data(conj Prefix(conj Buffer(conj Covered(conj
(YDH last s t Back(YB5 s t Frame))(conj _ _))))))).
- change(Ya3N(Yl t)bs hp);now rewrite Frame.
- intros h H;apply Grow;change(Yo(Yl t)h)in H;now rewrite Frame in H.
Qed.

Lemma YeaT(s t u v:S)bs arr:
Yl t=Yl s ->FLOOKUP(globals v)Ybz=FLOOKUP(globals u)Ybz ->
YcHE u s bs arr ->YcHE v t bs arr.
Proof.
intros F K(Header & A);split;[exact(Yhbt s t bs F Header)|].
intros buf Name;rewrite K in Name;exact(YikE s t bs arr buf F(A buf Name)).
Qed.
End QYS.

Module QcKo.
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

Definition Yj1G(s:S) (bs arr packet:word 64) (extra:word 64->N->Prop) :=
exists z h rows peers oldOwn oldTx,Yl s=Yl z /\
Yhn z h oldOwn bs oldTx arr rows peers /\
oldOwn(n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96 /\
(forall b k,extra b k ->oldOwn b k) /\
Ybhk z bs arr /\(forall later:word 64,w2n h<=w2n later ->Ys0 z h bs later rows peers).
End QcKo.

Module QuY.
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
Import QcH Qf3 Quz Q8L QY QU Qdw QQ QtA Qai QJ Qac QRF QcKo QN Qar QG Qabe Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yyc(bs:word 64)item b len:=
YV item b len /\w2n bs<w2n b+len.

Definition YcuC(s:S)bs arr packet:=
exists ws item,YaA s ws item /\Yj1G s bs arr packet(Yyc bs item).




Lemma Yj05(s z:S)h rows peers oldOwn oldTx ws item bs pl arr msg packet:
Yl s=Yl z ->YaA s ws item ->YjX pl bs msg item ->
Yhn z h oldOwn bs oldTx arr rows peers ->
oldOwn(n2w 88:word 64)(w2n bs+80-88) ->oldOwn packet 96 ->
(forall b k,Ydz msg item b k ->oldOwn b k) ->
(Ybhk z bs arr /\(forall later:word 64,w2n h<=w2n later ->Ys0 z h bs later rows peers)) ->
YcuC s bs arr packet.
Proof.
intros Frame Live Loc Top Prefix Packet More Prior.
exists ws,item;split;[exact Live|].
exists z,h,rows,peers,oldOwn,oldTx.
refine(conj Frame(conj Top(conj Prefix(conj Packet(conj _ Prior))))).
intros b k(Seg & High);apply More;split;[exact Seg|].
destruct(Loc b k Seg)as[(_ & Small)|L];[lia|exact L].
Qed.
End QuY.

Module QNX.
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
Import Qaz Qb7 Qck QeC QY Qan.


Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.



Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import QOr QdL.
Import Qk2.
Import QTK Qagt Quo QajD QzI QlH QUj.
Import Qe2 Qc9 Qx1 Qg7 Q2K Qda Qdp.
Import Qh6 QmA QfB Qrh QdJ Qnw QcH.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma Yi87 {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)b len:
(forall p n,YRO s hp tab size stride parts p n ->YS p n b len) ->
Ym3 s hp tab size stride parts(fun _ p=>records p) ->
Ym3 s hp tab size stride(Y8C parts b len)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdP s tab ks ns ord pos size stride cap ->
w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yj s tab 80=Word(n2w cap) ->
Yvl parts tab stride ks ns ord cap ->Yvl(Y8C parts b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
assert(Sep:forall c k,Ytq tab ks ns ord cap stride c k ->YS b len c k).
{ intros c k S;destruct(Ceiling c k(ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap
(conj Layout(conj End(conj Min(conj Installed(conj Apart S)))))))))))as[L|R];[now right|now left]. }
unfold Ynz;repeat split;apply Sep;unfold Ytq;auto 6. }
destruct Index as[(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Apart)|(Pop & Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto)))Apart).
- right;destruct Pop as(ks & ns & ord & half & pos & next & Apart & Ready & Nx & Twice & Min & Ak & An & Ao & End).
split.
+ exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _(proj1(proj1 Ready))End ltac:(lia)(proj2(proj2(proj1 Ready)80(n2w(2*half))ltac:(auto)))Apart).
+ destruct Rows as(nodes & next0 & N0 & N1 & Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros p n x Q Cell;apply(Same p n x(or_introl Q)Cell).
Qed.


 
Definition YcTE(zones:YzA)p len :YzA:=
fun ad k b n=>Ywc(zones ad k)b n /\YS b n p len.

Definition Ydzh {F}(s:state 64 F)hp dir p len:=
forall ad k l data count cap,Ysr s hp dir ad ->
Yj s ad(Yvm k)=Word l ->YfF s l data count cap ->
w2n data+cap*Ywv k<=w2n Yy ->
YS data(cap*Ywv k)p len.

Lemma Yi5s(s:state 64 HostMemory.HostMemory)hp dir parts records zones p len ws item:
YcF s hp dir parts records zones ->
YI5 s dir ->YaA s ws item ->YV item p len ->
Ydzh s hp dir p len ->
88<=w2n p ->24<=len ->w2n p+len<=w2n hp ->
let more:=Y8C parts p len in
let rs:=Ysr s hp dir in
let zs:=YcTE zones p len in
YcF s hp dir more rs zs /\Ycr more rs zs p len /\
forall c k,Ycr parts records zones c k ->Ycr more rs zs c k.
Proof.
intros D(top & ps & vs & us & ix & Dir & _ & _ & Gap)Live Seg Buff Low Size End more rs zs.
assert(top=hp)by(pose proof(proj1 D)as H;pose proof(proj1 Dir)as T;unfold Yo in H,T;rewrite H in T;now injection T).
subst top.
assert(Away:forall c k,Yea s hp dir parts rs zones c k ->YS c k p len).
{ intros c k J;exact(Gap ws item Live c k(or_introl(YFP _ _ _ _ _ _ _ _ _ _ Dir J))p len Seg). }
destruct(YJX _ _ _ _ _ _ D)as(H & Name & Base & Bounds & Index & Lists).
split.
- refine(conj H(conj Name(conj Base(conj _(conj _ _))))).
+ intros c k[J|(-> & ->)];[exact(Bounds c k J)|lia].
+ exact(Yi87 s hp dir 20 24 parts rs p len(fun c k J=>Away c k(or_introl J))Index).
+ destruct Lists as[At Rc Cov Sep Pair Fit];constructor.
* intros ad A k;destruct(At ad A k)as(l & data & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span & Hd & Buf).
exists l,data,n,cap;do 8(split;[assumption|]);split.
-- exists l,24;split;[split;[exact Hd|apply Away;right;right;exists ad,k;auto]|lia].
-- exists data,(cap*Ywv k);split;[split;[exact Buf|exact(Buff ad k l data n cap A Slot W Span)]|lia].
* intros ad A;destruct(Rc ad A)as(c & n & J & B);exists c,n;split;[now left|exact B].
* intros ad k c n A((b & m & J & L & U) & _).
destruct(Cov ad k b m A J)as(q & r & Old & Q & R);exists q,r;split;[now left|lia].
* intros ad peer k c n A B((b & m & J & L & U) & _).
specialize(Sep ad peer k b m A B J);unfold YS in *;lia.
* intros ad peer k j A B Diff c n q r((b & m & J & L & U) & _) ((v & t & V & X & Y) & _).
specialize(Pair ad peer k j A B Diff b m v t J V);unfold YS in *;lia.
* intros ad k c n A((b & m & J & L & U) & _);specialize(Fit ad k b m A J);lia.
- split.
+ split;[exists p,len;split;[right;auto|lia]|split].
* intros ad A;apply Away;right;left;auto.
* intros ad k c n A(_ & Clear);exact Clear.
+ intros c n((b & m & J & L & U) & Ad & Zone);split;[exists b,m;split;[now left|lia]|split].
* intros ad A;exact(Ad ad(A _ _ _ D)).
* intros ad k q r A((v & t & V & X & Y) & _).
specialize(Zone ad k v t(A _ _ _ D)V);unfold YS in *;lia.
Qed.
End QNX.

Module QHk.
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
Import Qc4 QdJ Qaq Qad QNX Qrh QiI QQ QfB Qae Qxe QN QmA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YPh {F}(s:state 64 F)dir p len:=
exists hp ps rs zs,YcF s hp dir ps rs zs /\
forall ad k b n,rs ad ->zs ad k b n ->YS b n p len.

Lemma Yf8n {F}(s t:state 64 F)dir p len hp top parts records zones:
YPh s dir p len ->YcF s hp dir parts records zones ->
mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n,Yea s hp dir parts records zones b n ->
forall a,YA b n a ->memory t a=memory s a) ->
YPh t dir p len.
Proof.
intros(h & ps & rs & zs & D & Gap)Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold Yo in P,Q;rewrite Q in P;injection P as <-.
exists top,ps,(Ysr s hp dir),zs;split.
- refine(YoN s t hp top dir ps ps _ zs
(YJX s hp dir ps rs zs D)M Dom Byte H G(or_introl eq_refl)Tab _).
intros b n R;exact(Keep b n(YFP s hp dir ps parts records zs zones b n Dir R)).
- intros ad k b n A;exact(Gap ad k b n(A _ _ _ D)).
Qed.

Lemma Yf8m {F}(s:state 64 F)dir p len:
YPh s dir p len ->forall h,Yo s h ->Ydzh s h dir p len.
Proof.
intros(hp & ps & rs & zs & D & Gap)h H ad k l data count cap A Slot(Base & _ & Size)End.
pose proof(proj1 D)as P;unfold Yo in P,H;rewrite H in P;injection P as <-.
pose proof(A _ _ _ D)as R.
destruct D as(_ & _ & _ & _ & _ & [Lists _ _ _ _ _]).
destruct(Lists ad R k)as(q & d & m & c & S & (B & _ & C) & _ & _ & Width & _ & _ & Bound & _ & b & n & Z & Low & High).
rewrite Slot in S;injection S as <-.
rewrite Base in B;injection B as <-.
rewrite Size in C;injection C as E.
assert(c=cap).
{ pose proof(w2n_lt Yy);rewrite !N.mod_small in E by nia;lia. }
subst c;specialize(Gap ad k b n R Z);unfold YS in *;lia.
Qed.
End QHk.

Module QLR.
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
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qn8 QPc QOK QdU Qbx QcX.

Import Qnw QHk QNX Qrh QiI QQ Qf3.

 
Definition Yaz5(s:S)dir:=
exists hp ps rs zs,YcF s hp dir ps rs zs /\
forall w q,YaA s w q ->forall c k,YV q c k ->
forall ad j b n,rs ad ->zs ad j b n ->YS b n c k.

Lemma YcKt(s:S)dir ws item:
Yaz5 s dir ->YaA s ws item ->
forall p k,YV item p k ->forall h,Yo s h ->Ydzh s h dir p k.
Proof.
intros(hp & ps & rs & zs & D & Gap)Live p k Seg.
apply Yf8m;exists hp,ps,rs,zs;exact(conj D(Gap ws item Live p k Seg)).
Qed.

Theorem Yk20(mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
YUY mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
Yaz5 s dir.
Proof.
intros(_ & ws & item & W & Data & Peer & _ & _ & hp & parts & records & zones & old & fresh & index &
H & Dir & _ & _ & _ & _ & _ & Name & _ & Start & Ready & _ & _ & _ & Floor & _ & _ &
(_ & _ & Protect) & _)Keys Low Above.
exists hp,parts,records,zones;split;[exact Dir|].
intros w q Live c k Seg ad j b bytes R Z.
pose proof(YbkB s ws bs pl msg X item(eq_trans Keys W)Data w q Live)as ->.
pose proof Data as(_ & _ & _ & _ & _ & _ & Loc & _).
destruct(Loc c k Seg)as[(_ & Small)|High].
- right;pose proof(proj2(proj2 Floor)ad j b bytes R Z);lia.
- exact(proj2(proj2(Protect c k(conj Seg High)))ad j b bytes R Z).
Qed.

Lemma Ycep(s t:S)dir:
Yl t=Yl s ->Yaz5 s dir ->Yaz5 t dir.
Proof.
intros E(h & ps & rs & zs & Dir & Gap).
exists h,ps,rs,zs;split;[exact(Yty s t h dir ps rs zs E Dir)|].
intros w q Live;apply(Gap w q);change(YaA(Yl s)w q);now rewrite <-E.
Qed.

Lemma YlUG(s t:S)dir hp top parts records zones ws item:
Yaz5 s dir ->YaA s ws item ->YaA t ws item ->
YcF s hp dir parts records zones ->
mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n,Yea s hp dir parts records zones b n ->
forall a,YA b n a ->memory t a=memory s a) ->
Yaz5 t dir.
Proof.
intros(h & ps & rs & zs & D & Gap)Before After Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold Yo in P,Q;rewrite Q in P;injection P as <-.
exists top,ps,(Ysr s hp dir),zs;split.
- refine(YoN s t hp top dir ps ps _ zs
(YJX s hp dir ps rs zs D)M Dom Byte H G(or_introl eq_refl)Tab _).
intros b n R;exact(Keep b n(YFP s hp dir ps parts records zs zones b n Dir R)).
- intros w q Live c k Seg ad j b n A.
destruct(live_cache_unique t ws item w q After Live)as(-> & ->).
exact(Gap ws item Before c k Seg ad j b n(A _ _ _ D)).
Qed.
End QLR.

Module QqZ.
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
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qn8 QPc QOK QdU Qbx QcX.

Import Qnw QHk QNX Qrh QiI QQ Qf3.

Import QLR Qac.
Definition Ylq(s:S)dir:=YI5 s dir /\Yaz5 s dir.

Lemma Ybol(s t:S)dir:
Yl t=Yl s ->Ylq s dir ->Ylq t dir.
Proof.
intros E(L & Z);exact(conj(layout_same s t dir E L)(Ycep s t dir E Z)).
Qed.
Definition YiD(bs buf:word 64)item :=
forall p k,YV item p k ->
w2n p+k<=w2n bs \/w2n buf+64<=w2n p.

Lemma Yk0I(s:S)ws bs pl msg X item buf:
w2n buf+64<=w2n msg+176 ->YgI s ws bs pl msg X item ->
YiD bs buf item.
Proof.
intros Low(_ & _ & _ & _ & _ & _ & Loc & _)p k Seg.
destruct(Loc p k Seg)as[(_ & Small)|High];[now left|right;lia].
Qed.
End QqZ.

Module QckD.
Import finite_map.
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
Import QyA Qix QnP QpL.
Import Qeb Qzi QCI.
Import QOK QPc Quz Qn8 QHF QavT Qd2.
Lemma YcT2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X(extra:word 64->N->Prop):
Yl t=Yl s ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun h a b c=>Yld X s dir packet h a b c /\forall p k,extra p k ->Ycr a b c p k) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun h a b c=>Yld X t dir packet h a b c /\forall p k,extra p k ->Ycr a b c p k).
Proof.
intros Frame[Tables(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & ((origin & registry & regions & Before & Accounts & Private) & ix & Named & Width60 & Live & Guard) & Protected) & IX)].
assert(Move:forall h reg rs,YcS s h reg rs ->YcS t h reg rs).
{ intros h reg rs G;eapply Yki;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
assert(After:Yld X t dir packet hp parts records zones).
{ split.
- exists origin,registry,regions;split;[exact(YrS X origin s t hp registry regions packet Frame Before)|split;[change(YiX(Yl t)hp dir registry regions X);rewrite Frame;exact Accounts|exact Private]].
- exists ix;split;[change(FLOOKUP(globals(Yl t))(Yae true)=Some(ValWord(Yv ix)));rewrite Frame;exact Named|split;[exact Width60|split;[change(Yay(Yl t)hp ix);rewrite Frame;exact Live|exact Guard]]]. }
split.
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with |- (_ /\ YzQ _ _ _ _ _ _) /\ _ => split;[|exact(conj After Protected)]end.
all:try match goal with |- _ /\ YzQ _ _ _ _ _ _ =>
split;[exact Packet|eapply Ya2S;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(Yty s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
Qed.




Lemma protected_frame {F}(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
Yl t=Yl s ->
YUY mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
YUY mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros E(L & w & item & W & Data & Peer & Rt & Reg).
split;[exact L|exists w,item;split;[exact W|split;[exact(YNv s t w bs pl msg X item L E Data)|]]].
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
(Ydz msg item)E Reg).
Qed.
End QckD.

Module Qa4v.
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
Import QaA QnS QbT QbM Qas QhO Qd2 QgC QY QT Qah QU QbC Qfn Qvv QAk QAH QaIW QaQA QQ Qab Qdp QJ Qarr Qzi Qix QaSs Qafv Qaa QDZ Qaq Qar QG QaSt QaXY QbpV QaO Qad Qbm Qagu Qae.
Import alignment.
Import panLang.
Open Scope N_scope.

 
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation YTI := (Yh guestFn_remove_storage_write).
Theorem Ybwr {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X(extra:word 64->N->Prop) (wanted:word 64->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>Yld X u dir packet h a b c /\
forall p l,extra p l ->Ycr a b c p l)in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yww s ->
(forall h,Yo s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->
Tables s ->named_storage_index_covered s X ->YbA s msg ->Yje s bs tx msg owns X ->
(forall h ix,Yo s h ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s h ix ->forall b n,YV ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\YA b n a) ->
Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
Yb5 20 X key ->Yb5 32 X slot ->
(exists outer,Yj s tx 32=Word outer /\YhJ s outer key) ->

evaluate(Yww,s)=(Some(panSem.Return ret),t) ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) /\
(forall flag,FLOOKUP(globals t)(Yae flag)=FLOOKUP(globals s)(Yae flag)) /\
(Tables t /\YbA t msg) /\Ymn s t tx wanted.
Proof.
intros owns Tables M Base At Bound EntryTables Coverage Stable Cover Ic Wc Ad Sl Id V Shape(Fit & Q) (_ & Qs)KeyOwned Run.
pose proof(Yd7 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & ((origin & src & R & Before & AI & _) & _) & _) & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.

destruct(Yd6y X origin s t hp src R packet dir key slot idx nv ret Before AI Ms Ad Sl Id V Shape Q Fit Qs Run)
as(top & rows' & R' & Grow & _ & _ & After & _).
assert(Words:forall b n a,X b n ->YA b n a ->memory t a=memory s a)
by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_ & _ & _ & _ & _ & H & _);pose proof(proj2 After)as(_ & _ & _ & _ & _ & P & Al & Lim).
assert(Span:w2n hp<=w2n top<=w2n Yy)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof ProofBatch0112.QaIW.add_keys as All;apply List.forallb_forall with(x:=k)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(Yao _ _ Closed(Yww,s)(proj1 Ms)AtKey _ _ Run). }
destruct ProofBatch0112.QaIW.storage_add_keeps_true_index as(Checked & AtTrue).
assert(TrueName:=Yao _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split.
{ intros a b A B;unfold Yo in A,B,H,P;rewrite H in A;rewrite P in B.
injection A as <-;injection B as <-;lia. }
split;[intros[];[exact TrueName|apply Names;cbn;tauto]|].
split;[split|split].
- refine(Yb8F s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh(((other & registry & regions & Before2 & AI2 & Sites) & st & Named & Width60 & CI) & Protect)Dir B T Group Sep.
destruct KeyOwned as(outer & SlotField & Indexed).
set(spec:=Build_record_table 32 20 24 8).
destruct(Ybg s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs & peer & ys & Eq & (_ & Field) & Width & Stride).
change(Yj s tx 32=Word(Yv peer))in Field;rewrite SlotField in Field;injection Field as ->.
assert(Member:List.In peer fresh)by(rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group peer(in_or_app _ _ _(or_intror Member))))as Ready.
destruct(YbIi s hp peer key Ready Indexed)as(_ & Read).
change(Yas peer=20)in Width;rewrite Width in Read.
assert(Qc:forall a,Yct key 20 a ->exists b n,parts b n /\YA b n a).
{ intros a A;destruct(Read a A)as(b & k & Seg & Cell);destruct(Sep peer(in_or_app _ _ _(or_intror Member))b k Seg)as((p & len & Known & Low & High) & _).
exists p,len;split;[exact Known|unfold YA in *;lia]. }
destruct(Yhbi X initial other s t hp registry regions packet dir key slot idx nv ret parts records zones M Base At Before2 AI2 Dir Ad Sl Id V Shape Fit Q Qc Qs
Sites Run)as(h & more & rs & zs & reg' & owners' & Le & Step & End & Sep' & Live & Owner).
pose proof(proj1 End)as Ph;unfold Yo in Ph,P;rewrite P in Ph;injection Ph as <-.
exists more,rs,zs;split;[exact Step|split;[exact End|split;[split;[exists other,owners',reg';auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(Yd6n s t hp top parts records zones more rs zs st X CI(Coverage hp st H Named(proj1 CI))Step(proj1 Span)D Byte Words)]]]|]]].
intros p l J;exact(YVE _ _ _ _ _ _ _ _ _(Protect p l J)(Bound hp H p l J)Step).
- exact(Ybxp s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yae false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(YbyC s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.
Theorem Ybws {F}(initial scan s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X(extra:word 64->N->Prop) (wanted:word 64->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>Yld X u dir packet h a b c /\
forall p l,extra p l ->Ycr a b c p l)in
mapped initial ->reached QG.entry_call initial YbX scan ->reached YbX scan YTI s ->
(forall h,Yo s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->
Tables s ->named_storage_index_covered s X ->YbA s msg ->Yje s bs tx msg owns X ->
(forall h ix,Yo s h ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s h ix ->forall b n,YV ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\YA b n a) ->
evaluate(YTI,s)=(Some(panSem.Return ret),t) ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) /\
(forall flag,FLOOKUP(globals t)(Yae flag)=FLOOKUP(globals s)(Yae flag)) /\
(Tables t /\YbA t msg) /\Ymn s t tx wanted.
Proof.
intros owns Tables M Root At Bound EntryTables Coverage Stable Cover Ic Wc Run.
destruct(YcyJ initial scan s(proj1 M)Root At)as(caller & key & slot & idx & _ & _ & _ & Ad & Sl & Id & _).
pose proof(Yd7 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & ((origin & src & R & Before & AI & _) & _) & _) & _).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Ms.

destruct(YdfK X origin s t hp src R packet dir key slot idx ret Before AI Ms Ad Sl Id Run)as(After & _).
assert(Words:forall b n a,X b n ->YA b n a ->memory t a=memory s a)
by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_ & _ & _ & _ & _ & H & _);pose proof(proj2 After)as(_ & _ & _ & _ & _ & P & Al & Lim).
assert(Span:w2n hp<=w2n hp<=w2n Yy)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof ProofBatch0112.QaQA.removal_keys as All;apply List.forallb_forall with(x:=k)in All;[|cbn[List.In]in In |- *;clear -In;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(Yao _ _ Closed(YTI,s)(proj1 Ms)AtKey _ _ Run). }
destruct ProofBatch0112.QaQA.storage_remove_keeps_true_index as(Checked & AtTrue).
assert(TrueName:=Yao _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split.
{ intros a b A B;unfold Yo in A,B,H,P;rewrite H in A;rewrite P in B.
injection A as <-;injection B as <-;lia. }
split;[intros[];[exact TrueName|apply Names;cbn;tauto]|].
split;[split|split].
- refine(Yb8F s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh(((other & registry & regions & Before2 & AI2 & Sites) & st & Named & Width60 & CI) & Protect)Dir B T Group Sep.
destruct(YeTq X other s t hp registry regions packet dir parts records zones key slot idx ret Before2 AI2 Sites Dir Ms Ad Sl Id(Names(strlit "bal_accounts")ltac:(cbn;tauto))Run)as(End & Live & Owner).
exists parts,records,zones;split;[apply Y0Z|split;[exact End|split;[split;[exists other,registry,regions;auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(Yd6n s t hp hp parts records zones parts records zones st X CI(Coverage hp st H Named(proj1 CI)) (Y0Z _ _ _ _) (N.le_refl _)D Byte Words)]]]|exact Protect]]].
- exact(Ybxp s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X Ts Stable H(proj1 Span)(Names(Yae false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(YbyC s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.
End Qa4v.

Module QbPk.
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

Lemma Ybym {F}(s t:state 64 F)bs tx msg fence first buf arr owns X extra:
YZ s bs tx msg fence first owns ->
YZ t bs tx msg fence first owns ->
YZ s bs tx msg fence first extra ->
Ydc s bs tx buf arr msg owns X ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) ->
memaddrs t=memaddrs s ->be t=be s ->Yb0 X s t ->
YZ t bs tx msg fence first extra.
Proof.
intros R T Ex(_ & _ & _ & _ & Cover)Grow D B Keep.
pose proof R as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct T as(p & _ & _ & _ & P & A & Cap & _ & _ & _ & _ & _ & Bt & Tt & _).
pose proof(YQ4 s bs tx msg fence first owns(fun _ _=>False)extra
(Yd8 s bs tx msg fence first(fun p k=>owns p k \/False)_ R ltac:(intros u k[J|[]];exact J))Ex)as Joint.
destruct(YyX s bs tx msg fence first h _ Joint H)as(os & fs & ws & Bl & Tr & Warm & Gr & Recover).
refine(Yd8 t bs tx msg fence first extra _(Recover t p P A(conj(Grow _ _ H P)Cap)
(eq_trans Bt(eq_sym Bs))(eq_trans Tt(eq_sym Ts))D B _) (fun _ _ J=>or_intror(or_intror J))).
intros a C.
assert(G:YcS s h owns(List.app(List.app os fs)ws)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Rd & Sep).
split;[exact Rd|intros u k b n J;exact(Sep u k b n(or_introl J))]. }
destruct(Cover h os fs ws H Bl Tr Warm G a C)as(b & l & J & Within);exact(Keep b l a J Within).
Qed.

Lemma Ykju {F}(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u extra=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra in
YUY mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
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
YUY mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Reg(L & w & item & W & Data & Peer & Rt & C) (Initial & Cov & _)Work Order Grow D B Keep Name Post.
assert(Bounds:forall h,Yo s h ->forall p l,Ydz msg item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as <-;exact(proj2(proj2(Bound p l J))). }
pose proof(Post _ Bounds C)as Next.
split;[exact L|exists w,item;split;[exact W|split]].
- exact(Yg1B s t w bs pl msg tx buf arr owns X item Order L D B Keep Work Data).
- split;[|exact(conj(Ybym s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)Rt Work Grow D B Keep)Next)].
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
End QbPk.

Module QdCK.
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
Import QaA Quz QOK QbPk QbM Qas Qd2 QbC QwY Qzi Qix QsV Qi4 Qad.
Open Scope N_scope.

Definition YdNO {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:=
forall mid sources,
YUY mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
YUY mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.

Lemma YfqE {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:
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
YdNO s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X.
Proof.
intros owns Reg Loop Work Order D B Kept Step mid sources Payload.
pose proof Payload as(_ & ws & item & _ & _ & _ & Rt & C).
assert(Bounds:forall h,Yo s h ->forall p l,Ydz msg item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as <-;exact(proj2(proj2(Bound p l J))). }
destruct(Step _ Bounds C)as(Grow & Name & _).
exact(Ykju mid s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources
Payload Loop Work Order Grow D B Kept Name(fun e H R=>proj2(proj2(Step e H R)))).
Qed.
End QdCK.

Module QdCL.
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
Import QaA Qa4v QdCK QbM Qas QiW Qac1 QhO QY QT Qah QU QbC Qfn Qvv Q9f QAH QaIW QaQA QaQB QwY QapK QQ Qdp Qaf QJ Qac Qei Qafv Qaa QN QG QsV Qalt Qaqr Qi4 QaQC QaWb Qa1Z Qa0c Qvu Qa0d QpJ.
Import alignment.
Import panLang.
Open Scope N_scope.

Theorem YkQR {F}(initial scan last baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv(Carry:(word 64->N->Prop)->state 64 F->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\Carry X u) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
(forall X u v,Yl v=Yl u ->Carry X u ->Carry X v) ->
(forall X u v,memaddrs v=memaddrs u ->be v=be u ->Yb0 X u v ->Tables X u ->Tables X v ->Ydc u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(Yae true)=FLOOKUP(globals u)(Yae true) ->YdNO u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->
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
assert(Effect:YdNO s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YfqE s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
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
assert(Effect:YdNO s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YfqE s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_ & _ & _ & Ic & Cover).
destruct(Ybws initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R
Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))
ltac:(intros a Bad;contradiction)E)as(Grow & Names & (End & _) & _).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(YuP baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YHo scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yl last)last(eq_sym(Id last))).
exact(YbQZ initial scan Inv(proj1 M)Root Calls scan last _(reached_root _ _)Run Logic.I(Frames scan _(Id scan)AtStart)).
Qed.
End QdCL.

Module Qa4w.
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
Import QaA Qbb QalG Qas Qyv QhO QY QU QbC QZ Qg6 Qfn Qvv QaQz Qbus QwY QapK QdL QQ QJ QbW QDZ QaR QN Qaq Qar QG QsV QaQD Qi4 QtB QrX Qvu QaO Qad Qbm QeE Qcd.
Import QwS.
Open Scope N_scope.

Import alignment.
Import panLang.

Lemma Ybgr {F}(s t:state 64 F)bs tx msg fence first owns X:
YZ s bs tx msg fence first owns ->
YZ t bs tx msg fence first owns ->
Yje s bs tx msg owns X ->Yb0 X s t ->
memaddrs t=memaddrs s ->be t=be s ->YcB s bs ->YcB t bs.
Proof.
intros(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & Block & Tx & Warm & Group & _)
(top & os2 & fs2 & ws2 & Top & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block2 & _ & _ & Group2 & _)
Cover Keep Dom Byte R.
assert(Frame:forall a,YhQ bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Block Tx Warm Group a C)as(p & k & A & S);exact(Keep p k a A S). }
destruct R as(h & item & P0 & (D & Cell) & R & W).
unfold Yo in H,P0;rewrite H in P0;injection P0 as <-.
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block In)as(pre & q & post & ListEq & Sq & _).
assert(Member:List.In q os)by(rewrite ListEq;apply in_elt).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Group q I)as(Ready & Apart).
assert(E:item=q).
{ apply(Ya6 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaC record_offset]in Q;congruence. }
subst item.
assert(Slot:Yj t bs 72=Word(Yv q)).
{ unfold Yj;rewrite Frame;[exact Cell|left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Rt:YaM t hp q).
{ apply(Yed s t hp q R Dom Byte).
intros b len x Seg C;apply Frame;right;right;right;exists q,b,len;auto. }
destruct(Ybg t bs _ _ _ Block2 In)as(xs & q2 & ys & Eq & (_ & V) & _).
assert(J:List.In q2((os2++fs2)++ws2))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group2 q2 J))as Ready2.
assert(q=q2)by(apply(Ya6 t hp top q q2(proj1 Rt)Ready2);cbn[YaC record_offset]in V;congruence).
subst q2;exists top,q;split;[exact Top|split;[split;[now rewrite Dom|exact Slot]|exact(conj(conj Ready2(proj2 Rt))W)]].
Qed.
End Qa4w.

Module QdCM.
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
Import QaA QRO QE4 QckD QOK QdCL QalG Qas Qyv QhO QT QU QbC QZ QGa Qfn Qvv QaQz QwY QapK QQ QlT QaWd QJ Qix QN Qaq QG QazM Qaz QsV QaQD QwS QtB QrX Qvu QaVs QqW.
Import alignment.
Import panLang.
Open Scope N_scope.

Import Qa4w Qg6.
Theorem YkQQ(initial scan last baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv hp outer sources(wlo:N):
let Carry:=fun X u=>YhU u hp sources X /\Ylr u bs bo buf(Ydu sources) /\YTX u bs tx sources /\(Ybx scan msg ->Yl6 u msg) /\YUY scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources /\(YcB bentry bs ->YcB u bs) /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))in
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
refine(YkQR initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R & P & St & Hdr & Payload & Link & (Q & Rw & Wy & W24) & Tx);split;[exact(YRe u v hp sources X E R)|split;[exact(YUe u v bs bo buf _ E P)|split;[exact(Ya0q u v bs tx sources E St)|]]].
split;[intro Seed;exact(YaD0 u v msg E(Hdr Seed))|split;[exact(protected_frame scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources E Payload)|split;[intro I;exact(YmT u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YKV u v bs tx buf arr E Q)|split;[exact(Ypa u v bs _ E Rw)|split]].
+ intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+ intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R & P & St & Hdr & Payload & Link & (Q & Rw & Wy & W24) & Tx);split;[exact(Yalw u v hp sources X R D B W)|split].
+ refine(Ya49 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row & Member & Width & Seg);exact(proj2(R row Member Width)b len Seg).
+ split;[exact(Yg93 u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)|].
split;[intro Seed;exact(Ya9a u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(Effect scan sources Payload)|]].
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
End QdCM.

Module Qa5N.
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
Import QaA Qbb QbM Qvd Qew Qas QY QT QU QblM QbC Qan QZ Qg6 Qfn Qagz QavT QapK QKs QasJ Qai Qbn QJ QbW Qzi Qes Qix Qaa QDZ QaR QMP Qaq Qar QG QsV Qi4 QcjH QaO Qad Qbm.
Open Scope N_scope.

Import panLang.
Local Abbreviation index_body := (Yh guestFn_idx_start_storage).
 

Theorem Yfbl input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X scope:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YdB en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X en dir packet) ->
Ydc en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
sourceBase<=w2n bs ->w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
YbA en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n /\YA b n a) ->
(forall h,Yo en h ->w2n bo+72<=w2n h) ->
(forall hp st,Yo en hp ->FLOOKUP(globals en)(Yae true)=Some(ValWord(Yv st)) ->Yay en hp st ->w2n bs<=w2n(Yv st)) ->YrR en bs ->
(forall h st,Yo en h ->FLOOKUP(globals en)(Yae true)=Some(ValWord(Yv st)) ->Yay en h st ->forall b len,YV st b len ->X b len) ->
(forall addr,Ya en(strlit "addr")addr ->YmU en tx addr) ->
YTO start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YZ t bs tx msg fence first owns ->YcB en bs ->YcB t bs.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room HeaderFloor Separation Covers ArgKey Sites Run Cut End Index.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YTm en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin & registry & R & ks & ns & ord & half & parts & records & zones & hp & r & ix & Name & Size & (Live & CProt) & H & Group & Priv & Dir & Db & AT & Bind & Ready & W & Str & Bound & Buffer & Apart & Ret & RowLow & PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr & slot & ws & item & A & S & Suffix & Alloc & CacheSites & WsLow & WC & (HeadEnd & CacheSeg) & Peer & InitialCache & PI).
pose proof(ArgKey addr A)as Key.
assert(SepBuf:forall b n,YD7 bs r b n ->YS b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _).
assert(ht=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybg en bs _ _ YaC Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & _).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yj en bs 72=Word(Yv q))in Field.
assert(q=r)by(apply(Ya6 en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YS in *;lia. }
pose proof(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht & os & fs & ws0 & Ptr & Pal & Lim & BL & TL & MF & Fst & Limit & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Index as(h0 & old & Ph & (_ & Field) & Link & _).
unfold Yo in Ph;rewrite H in Ph;injection Ph as <-.
assert(old=r)by(apply(Ya6 en hp hp old r(proj1 Link)(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence).
subst old.
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en(YP9 true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->YmU g tx addr ->evaluate(YP9 true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer & SlotField & Indexed)Get Time.
exact(proj1(proj1(Ydo0 input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(Yn _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Suffix u h(Yn _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(Yhh true)pre ->Tables pre ->Yo pre h ->exists Z,(forall b n,Z b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n h) /\(forall b n,Z b n ->YS b n buf 64) /\YCY pre h buf Z /\YZ pre bs tx msg fence first owns /\Yje pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z & B & Diff0 & LiveZ & C & Rest);exists Z;exact(conj B(conj Diff0(conj LiveZ(conj(proj1 Tb)C)))). }
specialize(Room hp H).
destruct(Yi9h input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret D Sys At U Pair Ret Link RowLow Room ltac:(lia)H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia)SepBuf CacheSites ltac:(lia)ltac:(lia)ltac:(lia)Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)
as(h & q & P & _ & _ & Eq & Loc & Lq & Rq & Choice).
pose proof(proj1(proj2 Rq))as Slot.
exists h,q;split;[exact P|split;[exact Slot|split;[exact Lq|]]].
destruct End as(h2 & os2 & fs2 & ws2 & H2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & GroupT & _).
destruct(Ybg t bs _ _ YaC Block ltac:(apply in_or_app;right;left;reflexivity))as(xs & q2 & ys & E & (_ & V) & Width & _).
assert(J:List.In q2((os2++fs2)++ws2))by(apply in_or_app;left;apply in_or_app;left;rewrite E;apply in_elt).
assert(q=q2)by(apply(Ya6 t h h2 q q2(proj1 Lq)(proj1(proj1 GroupT q2 J)));pose proof(proj2 Slot);cbn[YaC record_offset]in V;congruence).
subst q2;exact Width.
Qed.
End Qa5N.

Module QdCN.
Import QbnA Q6F Q4N.
Import QU.
Import QE4 QRO QlT.
Import Q9o.
Import QaQz.
Import QapK.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 Qvd Q3n QG.

Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Q9f Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qix Qalt Qac1 QiW Qei Q9f Qvv Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QrX Qu7 Qba1.
Import QaQD QtB.
Import QbDx QaR Qix.

 

Import QbHb QbKC QaVs QbYL QGa QaWd QqW Qaz Qi4.
Import Qare QwS QajU Qagz QgA QmF Qa1X.

 
Import QazM Qc3Q.
Import QdCM QOK.
Import Qa5N Qg6.
Theorem YjdI input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YbX scan ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\YTX u bs tx sources /\(Ybx scan msg ->Yl6 u msg) /\YUY scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources /\(YcB bentry bs ->YcB u bs) /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YF<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
Yia scan tx hp0 outer sources ->
88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
(forall s X,reached YbX scan(Yh guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Ydc s bs tx buf arr msg owns X ->YUY scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->YmU s tx addr) ->
YTO start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuO s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Tables(Ygy s t X)t ->Ydc t bs tx buf arr msg owns(Ygy s t X) ->
YhU t hp0 sources(Ygy s t X) ->
YUY scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygy s t X)sources) ->
evaluate(YbX,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(YkQQ start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof Live as(((X & Ts & Work & Rows & G & St & Hdr & Cache & Link & ((Prot & Rws & Wy & W24) & TxS)) & Stable) & Obs & Snap).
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
assert(StT:YTX t bs tx sources).
{ refine(Ye9Y s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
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
exact(conj(conj(ex_intro _(Ygy s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj StT(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(YuP baseline s t tx wanted Obs Observed)(YHo scan s t _ _ tx Snap E Outer))).
Qed.
End QdCN.

Module Qc4J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QfR Qn8 Quz QaP2 QbpN Qbuh QOK QhO Qah Qvv QwY QJ Qac QaR QN Qaq Qmd Qi4 Qcg.
Open Scope N_scope.
Import Ast.
Local Opaque guestAst Yi.

 
Lemma Yk1N {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
Ykf s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
forall b len,X b len ->YS b len packet 96.
Proof.
intros((_ & hp & parts & records & zones & old & fresh & index & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & ((origin & registry & regions & Inv & _) & _)) & _) & _)b len J.
destruct Inv as((_ & Sep & _) & _ & _ & _ & _ & Out & _).
exact(proj1(proj2(proj2(proj2(Sep b len J))))packet 96 Out).
Qed.

Definition YhgL {F}(mid s:state 64 F)bs pl tx msg fence first X:=
88<=w2n pl /\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
YgI s ws bs pl msg X item /\
YZ s bs tx msg fence first(Ydz msg item).

Import QrX.
Definition Ydlp(X:word 64->N->Prop)sources(p:word 64)k:=
X p k /\forall q l,Ydu sources q l ->YS q l p k.

Lemma Ykjt {F}(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
YUY mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
YhgL mid s bs pl tx msg fence first(Ydlp X sources).
Proof.
intros(L & ws & item & W & Data & Peer & Rt & _).
split;[exact L|exists ws,item;split;[exact W|split;[|exact Rt]]].
refine(Yv1 s ws bs pl msg X _ item Data _).
intros p k High J;split;[exact J|].
intros q l S;exact(proj1(Peer p k High)q l(or_introl S)).
Qed.

Lemma YiLD {F}(b mid s final:state 64 F)bs pl tx msg fence first X:
code b=Yi ->reached YbG b YbX mid ->
evaluate(YbG,b)=(None,final) ->
Yl final=Yl s ->YhgL mid s bs pl tx msg fence first X ->
Yawe final bs pl tx msg fence first X.
Proof.
intros C At Run E(L & ws & item & W & Data & Rt).
apply(YeAj s final bs pl tx msg fence first X E).
split;[exact L|exists ws,item;split;[|exact(conj Data Rt)]].
rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)YbG b _ _ C
ltac:(vm_compute;reflexivity)At))in W.
rewrite <-(f_equal(@globals 64 F)E:globals final=globals s).
rewrite(Yao _ _(proj1 decoder_keeps_ws)(YbG,b)C
ltac:(vm_compute;reflexivity)_ _ Run);exact W.
Qed.
End Qc4J.

Module QdCO.
Import QqZ QLR.
Import QbpN QfR.
Import Qbuh Qn8 Quz QZ Qi4.
Import QbnA Q6F.
Import QapK Qew QU.
Import QE4 QRO QlT.
Import QsV.
Import QWn.
Import Qawp Q4N Q8q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Qvv Qfn Q9f QaPi QTc QaLJ QaKd Qvd Qew Qcs Qan Qai QaW QeY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QaNy QaP3.
Import panLang.
Import QaYY QT3 QcE Qf2 Qah QQA Qvv QUI Qbx QaO Qn4 QdV Qbm QbI QaT Qa9 QaP.
Local Abbreviation scan_loop:=(While outer_guard Ydw).
Import QAO QKU.
Import QyA QNs QbT QaG Qar Qaq Qad Qf8.

Import Qa1d Qa1Y Qbco QwS QAk QsV Q9f QaR Qix.

 

Import Q9o.
Import QaQz.
Import QapK.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
Import list.
Import pan_commonProps.
Import Qaz Qb7 Qck QeC Qan.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import QT QU Qck QaD Qge QdL QQ Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.
Import Qbf Qa9 Qcq QcV QaT Qa4.
Import Qba Qafv QeY Qth Qah.
Import Qi4 Qvd Q3n.
Import QbC QaA ProtectedGlobal Qab QZ QIq QaA5 QiI.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qalt Qac1 QiW Qei Q9f Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.
Import Qu7 Qba1.
Import QaQD.
Import QbDx QwS Qare Qa1X QaR Qix.

Import QGa QbYL Qcvt QbKC QaVs QqW Qaz.
Import QbHb QwY Qvv.
Import Qvu QtB QrX.


Import Qyn Qcvu Q9o Qyv QK0 Qbb Qbm QbW Qar QY.
 
Import QbgF QOK QbO6 Qa64.
Import QVV QdCN Qmd.
 
Import QazM Qcvv QaBI.
Import Qr3 Qatu.
Import Qg6.
Import Qc4J.
Import Qnw.
Import Q0S QRO.
Theorem Yki8 input ctxt s0 k out(sys:state 64 HostMemory.HostMemory)en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)hp0 outer sources(len0:N):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/YgB pl bo a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk en ->
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->w2n bo+72<=floor ->
Ywa b bs ->Yia b tx hp0 outer sources ->YhU b hp0 sources seed ->
(forall p k,Ydu sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0) ->
Ybx b msg ->w2n msg+176<=w2n fence+len0 ->
Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0(Ydu sources) ->
Ydf9 b fence ->(forall hp,Yo b hp ->w2n hp<=w2n fence+len0) ->
(wanted(pl+n2w 48)%w /\
Yawe b bs pl tx msg fence first seed /\
forall(_:exists v,YfM sources v),
Ya9b b bs pl msg sources /\
forall mid,reached YbG b YbX mid ->
let Loop:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\YjJ u bs tx buf arr) /\YbA u msg) /\Ymn b u tx wanted /\Ykj mid u tx in
(forall s X,reached YbX mid(Yh guestFn_idx_start_storage)s ->Done s ->Yl6 s msg ->Loop X s ->Ydc s bs tx buf arr msg owns X ->YUY mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->YmU s tx addr) ->
YTO start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuO s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Loop(Ygy s t X)t ->Ydc t bs tx buf arr msg owns(Ygy s t X) ->
YhU t hp0 sources(Ygy s t X) ->
YUY mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygy s t X)sources)) ->
evaluate(YbG,b)=(None,final) ->
(exists Z,Ykf final bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
Yawe final bs pl tx msg fence first(Ydlp Z sources) /\
YhU final hp0 sources Z /\Yia final tx hp0 outer sources /\
Ydc final bs tx buf arr msg owns Z /\YTX final bs tx sources /\
Ylr final bs bo buf(Ydu sources)) /\
(YcB b bs ->YcB final bs) /\YnL b bs bo arr tx buf lo final /\(forall a,YA tx 72 a ->memory final a=memory b a) /\Ymn b final tx wanted /\Ylq final dir /\Yl6 final msg /\YatW final bs.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Emp Dir0 Rows0 Inside Warm Fit Seed Ceiling Limit0(WantedPl & InitCache & Sites0)Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
set(Need:=fun a=>wanted a \/ (lo<=w2n a /\YbPn pl bs a)).
assert(Sp:104<=lo)by(unfold lo;change(w2n YF)with 2701132496;lia).
assert(RangeN:forall a,Need a ->104<=w2n a /\w2n a+8<=floor).
{ intros a[W|(L0 & _ & E)];[exact(Range a W)|lia]. }
assert(SelN:forall a,Need a ->(88<=w2n a /\w2n a+8<=w2n bs) \/YgB pl bo a).
{ intros a[W|(L0 & _ & E)];[exact(Selected a W)|left;lia]. }
assert(WordsN:forall a,Need a ->Yfx owns lo bs arr buf a).
{ intros a[W|(L0 & E)];[exact(Words a W)|].
exact(Yg1J bs pl rows n bo arr tx log buf fence first packet stop lo a ltac:(lia)L0 ltac:(lia)E). }
destruct(YfAd b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 seed(Ydu sources)
True Seed Ceiling Limit0(fun _=>InitCache))as(Extra & Joined & InsideEx & Bind).
set(AllParts:=fun p k=>Ydu sources p k \/ Extra p k).
assert(AllInside:forall p k,AllParts p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0).
{ intros p k0[J|J];[exact(Inside p k0 J)|exact(InsideEx p k0 J)]. }
destruct(Yf5E input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib Need seed len0 AllParts
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend RangeN SelN Msg Init KB Nib L F I Before Hi Align Stable WordsN U P Cut Cb Rb BoArr88 ArrBuf ArrFloor AllInside Warm Fit Joined Run)
as(mid & TailS & (((Facts & Sep) & Dsc & KeepN) & LinkMid & WarmMid & Src & SnapMid & Em & CarryMid & TxMid) & Empty & LastS).
pose proof(fun a(W:wanted a)=>KeepN a(or_introl W))as Keep.
destruct LastS as(endTail & returnTail & Eval & Exit & Clock).
destruct Facts as(Y & Ext & (RegisteredMid & NamedSpan & SepMid & ReadMid & CoverMid) & WorkMid).
assert(HeadFloor:Y2n mid bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(NamedSpan hp ix Pt Named Rd(Yv ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof Src as(Slab & RtAll & KeepAll & Kai).
pose proof(Yd8 mid bs tx msg fence first(fun p k=>owns p k \/Ydu sources p k)_ RtAll
ltac:(intros p k0[J|J];[now left|right;now left]))as Rt.
assert(Kept:Yb0(Ydu sources)b mid)by(intros p k0 a J;exact(KeepAll p k0 a(or_introl J))).
pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsMid & _).
pose proof(YKW b mid tx hp0 outer sources Dir0 SnapMid TsMid)as Directory.
pose proof(YayM b mid hp0 sources seed Y Rows0(proj1 SnapMid) (proj1(proj2 SnapMid))Ext Kept)as InitialRows.
pose proof(source_peers mid bs tx msg fence first bo buf dir owns(Ydu sources)Rt NamedSpan Before Hi
(fun p l S=>proj1(Inside p l S)))as GeometryMid.
assert(K88:88<=w2n(YE bs))by(unfold lo in L;change(w2n YF)with 2701132496 in L;lia).
pose proof(Yn _ _ _ _ _ _ SiteS(Yn _ _ _ _ _ _ Build TailS))as ToMid.
pose proof(Yg92 mid bs tx msg fence first owns sources Rt(Em Emp))as St.
destruct(Bind Logic.I)as(ws0 & item & W0 & Data & EqExtra).
pose proof(proj1 InitCache)as Lpl.
assert(Mb:=path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build))).
assert(Input:Ymn b mid tx(YbPn pl bs)).
{ split;[exact Dsc|].
pose proof(proj1(Words _ WantedPl))as Limit.
rewrite Yq in Limit by(pose proof(w2n_lt bs);lia).
intros a W;apply KeepN;right;split;[destruct W;lia|exact W]. }
assert(RowSeed:Ya9b b bs pl msg sources).
{ destruct(classic(exists v,YfM sources v))as[Used|NoneUsed].
- exact(proj1(Sites0 Used)).
- intros w q V Name Scan p len High c k0(r & Ir & Width & Seg).
exfalso;apply NoneUsed;exists(Yv r),r;exact(conj Ir(conj eq_refl Width)). }
assert(CacheMid:YUY mid mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Y sources).
{ refine(Ykjf b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Y sources item len0 AllParts ws0 seed
Src RegisteredMid NamedSpan Hi _ AllInside RowSeed Lpl W0 _ Data Ext(proj1 SnapMid)(proj1(proj2 SnapMid))Input).
- intros p k0 J;right;now rewrite EqExtra.
- rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)YbG b _ _(proj1 Mb)
ltac:(vm_compute;reflexivity)TailS));exact W0.
}
assert(HdrMid:Ybx mid msg ->Yl6 mid msg).
{ destruct Rt as(hM & oM & fM & wM & _ & _ & _ & _ & TX & FM & _).
exact(YaDZ mid msg dir buf NamedSpan ltac:(lia)). }
assert(End:exists u Z,Yl6 u msg /\YUY mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources /\Yl final=Yl u /\
Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
Ydc u bs tx buf arr msg owns Z /\YhU u hp0 sources Z /\
Ylr u bs bo buf(Ydu sources) /\YTX u bs tx sources /\
(YcB b bs ->YcB u bs) /\YnL b bs bo arr tx buf lo u /\(forall a,YA tx 72 a ->memory u a=memory b a) /\
Ymn b u tx wanted /\Ykj mid u tx).
{ destruct(classic(exists v,YfM sources v))as[Used|NoneUsed].
2:{ destruct Directory as(Ts & Slot & Ready & Term).
destruct(YdAh mid hp0 outer sources(proj1 Ready)
(YaBL mid hp0 outer sources Ready Term))as(count & order & nodes & Count & _ & _ & Items).
assert(Zero:count=n2w 0).
{ destruct(N.eq_dec(w2n count)0)as[Z|NZ];[rewrite <-(n2w_w2n count),Z;reflexivity|].
destruct(Items(n2w 0)ltac:(change(w2n(n2w 0:word 64))with 0;lia))as(i & v & _ & _ & V).
exfalso;apply NoneUsed;exists v;exact V. }
subst count.
assert(Short:Yo5 mid).
{ exists tx,(Yv outer);exact(conj Ts(conj Slot(proj2 Count))). }
exists mid,Y;split;[exact(HdrMid WarmMid)|split];[exact CacheMid|].
exact(conj(Empty Short)(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))
(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj LinkMid(conj CarryMid(conj TxMid(conj(conj Dsc Keep)(YSI mid tx))))))))))). }
pose proof(Sites0 Used)as(_ & SiteMid).
pose proof(SiteMid mid TailS)as Sites.
assert(AtEnd:=YjdI input ctxt s0 k sys mid endTail b b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo returnTail lower hp0 outer sources lo D SysR ToMid U P BufKey
(conj(conj(ex_intro _ Y(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj HdrMid(conj CacheMid(conj LinkMid(conj CarryMid TxMid))))))))))Sep)(conj(conj Dsc Keep)(YSI mid tx)))
ltac:(lia)ArrFloor ltac:(unfold sourceBase;change(w2n YF)with 2701132496 in *;unfold lo in L;lia)ltac:(unfold lo in L;lia)ltac:(lia)BoFloor BOend Before Hi Align Words Directory K88 BO BoArr88 ArrBuf BsKey
(fun s0' X0 Here Live Ts Work Payload=>Sites s0' X0 Here ltac:(destruct Live as(((X1 & T1 & W1 & R1 & G1 & _ & _ & _ & _ & ((P1 & _) & _)) & S1) & O1 & N1);exact(conj(conj(ex_intro _ X1(conj T1(conj W1(conj R1(conj G1 P1)))))S1)(conj O1 N1)))ltac:(destruct Live as(((x1 & _ & _ & _ & _ & _ & HM & _) & _) & _);exact(HM WarmMid))Ts Work Payload)
Eval ltac:(lia)).
destruct AtEnd as(((Z & Post & Work & RowsDone & GeoDone & StableDone & HeaderEnd & PayloadDone & LinkDone & (CarryDone & TxDone)) & StableZ) & Obs & Snap).
exists endTail,Z;split;[exact(HeaderEnd WarmMid)|split];[exact PayloadDone|].
exact(conj Exit(conj Post(conj Work(conj RowsDone(conj GeoDone(conj StableDone(conj LinkDone(conj CarryDone(conj TxDone(conj Obs Snap)))))))))). }
clear Exit Eval Clock endTail.
destruct End as(endTail & Z & Header & Protected & Exit & Post & Work & RowsDone & GeoDone & StableDone & LinkDone & CarryDone & TxDone & Obs & Snap).
pose proof(Y3y endTail final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z Exit Post)as LF.
pose proof(proj1(Yd7 final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 LF)))as(hN & osN & fsN & wsN & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsN & _).
pose proof(YCo mid endTail final tx Exit Snap)as SnapN.
pose proof(Ykjt mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected)as CacheDone.
pose proof(YiLD b mid endTail final bs pl tx msg fence first(Ydlp Z sources) (proj1 Mb)TailS Run Exit CacheDone)as FinalCache.
split;[exists Z;split;[exact LF|refine(conj FinalCache _);split;[exact(YRe endTail final hp0 sources Z Exit RowsDone)|split;[exact(YKW mid final tx hp0 outer sources Directory SnapN TsN)|exact(conj(YyA endTail final bs tx buf arr msg owns Z Exit Work)(conj(Ya0q endTail final bs tx sources Exit StableDone)(YUe endTail final bs bo buf _ Exit GeoDone)))]]]|split;[intro Link;exact(YmT endTail final bs Exit(LinkDone Link))|split]].
- destruct CarryDone as(P1 & R1 & W1 & B1);split;[exact(YKV endTail final bs tx buf arr Exit P1)|split;[exact(Ypa endTail final bs _ Exit R1)|split]].
+ intros y G Ly Ky;rewrite<-(W1 y G Ly Ky);exact(f_equal(fun z=>memory z y)Exit).
+ intros off FitOff;rewrite<-(B1 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)Exit).
- split.
2:{ split;[exact(YuP b endTail final tx wanted Obs(YF3 endTail final tx wanted Exit))|].
assert(KeysEnd:FLOOKUP(globals endTail)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws")).
{
rewrite <- (f_equal(@globals 64 HostMemory.HostMemory)Exit:globals final=globals endTail).
rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)YbG b _ _(proj1 Mb)
ltac:(vm_compute;reflexivity)TailS)).
exact(Yao _ _(proj1 decoder_keeps_ws)(YbG,b)(proj1 Mb)
ltac:(vm_compute;reflexivity)_ _ Run). }
split.
2:{ split;[exact(YaD0 endTail final msg Exit Header)|].
exact(Yhbv endTail final bs Exit
(Yk2G mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd)). }
apply(Ybol endTail final dir Exit);split.
- exact(Yk2f mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd ltac:(lia)ArrFloor).
- exact(Yk20 mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd ltac:(lia)ArrFloor). }
intros a Ca;rewrite<-(TxDone a Ca);exact(f_equal(fun z=>memory z a)Exit).
Qed.
End QdCO.

Module Qx6.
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

Import QXp Qbb QdL QtA Qa9 Qac QDZ QaG QaR Qaq Qar Qi4 QwS Qare QrX QaT.
Open Scope N_scope.

 
Definition Yqs {F}(origin s:state 64 F)bs tx sources:=
exists h os fs,List.Forall2(YaP s bs)block_rows os /\
List.Forall2(YaP s tx)tx_rows fs /\
(forall r,List.In r(os++fs) ->Ybb s h r) /\
(forall r,List.In r(os++fs) ->Yat(Ydu sources)r) /\Yb0(YOG bs tx(os++fs))origin s.

Lemma Yeze {F}(origin s:state 64 F)bs tx sources h os fs:
Yqs origin s bs tx sources ->
List.Forall2(YaP s bs)block_rows os ->
List.Forall2(YaP s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybb s h r) ->
(forall r,List.In r(os++fs) ->Yat(Ydu sources)r) /\
Yb0(YOG bs tx(os++fs))origin s.
Proof.
intros(h0 & os0 & fs0 & B & T & R & Apart & Earlier)Bl Tr Ready.
assert(Eo:os0=os)by(exact(Yr0 s h0 h bs _ _ _ B Bl
(fun r I=>R r(in_or_app _ _ _(or_introl I)))(fun r I=>Ready r(in_or_app _ _ _(or_introl I))))).
assert(Ef:fs0=fs)by(exact(Yr0 s h0 h tx _ _ _ T Tr
(fun r I=>R r(in_or_app _ _ _(or_intror I)))(fun r I=>Ready r(in_or_app _ _ _(or_intror I))))).
subst os0 fs0;exact(conj Apart Earlier).
Qed.

Lemma Ya41 {F}(origin s t:state 64 F)bs tx sources h os fs:
Yqs origin s bs tx sources ->
List.Forall2(YaP s bs)block_rows os ->
List.Forall2(YaP s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybb s h r) ->
w2n bs+72<dimword 64 ->w2n tx+72<dimword 64 ->
memaddrs t=memaddrs s ->be t=be s ->Yb0(YOG bs tx(os++fs))s t ->
Yqs origin t bs tx sources.
Proof.
intros St B T R LB LT D Byte Keep.
exists h,os,fs;split;[|split;[|split]].
- exact(Y1W s t bs _ _ 72 D LB Yacj
(fun a C=>Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)B).
- exact(Y1W s t tx _ _ 72 D LT YBv
(fun a C=>Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)T).
- exact(YaDV s t h h bs tx _ D Byte(N.le_refl _)Keep R).
- destruct(Yeze origin s bs tx sources h os fs St B T R)as(Away & Earlier).
split;[exact Away|].
intros b len a J C;exact(eq_trans(Keep b len a J C)(Earlier b len a J C)).
Qed.

Lemma Ybsx {F}(origin s t:state 64 F)bs tx msg fence first owns X sources:
YZ s bs tx msg fence first owns ->
Yje s bs tx msg owns X ->
memaddrs t=memaddrs s ->be t=be s ->Yb0 X s t ->
Yqs origin s bs tx sources ->Yqs origin t bs tx sources.
Proof.
intros(h & old & fs & ws & H & _ & _ & B & T & MF & Fst & Limit & _ & _ & Bl & Tr & W & Group & _)Cover D Byte Keep St.
specialize(Cover h old fs ws H Bl Tr W Group).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os & tail & Bo & _ & ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
refine(Ya41 origin s t bs tx sources h os fs St Bo Tr
(fun r I=>proj1(proj1 Group r(Incl r I)))_ _ D Byte _);try(pose proof(w2n_lt h);lia).
intros b n a Owned C.
assert(Cell:YhQ bs tx msg(((os++tail)++fs)++ws)a).
{ destruct Owned as[(-> & ->)|[(-> & ->)|(r & I & S)]].
- left;unfold YA in *;lia.
- right;left;exact C.
- right;right;right;exists r,b,n;exact(conj(Incl r I)(conj S C)). }
destruct(Cover a Cell)as(p & k & A & L);exact(Keep p k a A L).
Qed.

Lemma Yaaw {F}(origin s t:state 64 F)bs tx sources:
Yl t=Yl s ->Yqs origin s bs tx sources ->Yqs origin t bs tx sources.
Proof.
intros Frame(h & os & fs & B & T & R & Apart & Em). exists h,os,fs;split;[|split;[|split]].
- change(List.Forall2(YaP(Yl t)bs)block_rows os);now rewrite Frame.
- change(List.Forall2(YaP(Yl t)tx)tx_rows fs);now rewrite Frame.
- intros r I;exact(YGK s t h r Frame(R r I)).
- split;[exact Apart|].
intros b len a J C;exact(eq_trans(f_equal(fun z=>memory z a)Frame)(Em b len a J C)).
Qed.

Lemma YaOx {F}(s:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)sources:
YZ s bs tx msg fence first(fun b n=>owns b n \/Ydu sources b n) ->
Yqs s s bs tx sources.
Proof.
intros(h & old & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & _ & Group & _).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os & tail & Bo & _ & ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
exists h,os,fs;split;[exact Bo|split;[exact Tr|split]].
- intros r I;exact(proj1(proj1 Group r(Incl r I))).
- split;[|intros b len a J C;reflexivity];intros r I b n c k S;exact(proj2(proj1 Group r(Incl r I))b n c k(or_intror S)).
Qed.
End Qx6.

Module QbTK.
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
Local Opaque evaluate Yi guestAst.
Theorem Ydzz {F}(start s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X(extra reserve:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet) ->
Ydc s bs tx buf arr msg owns X ->
Yqs start s bs tx sources ->
Ylr s bs bo buf(Ydu sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YeL s bs arr ->YbT s tx ->
YhU s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
YZ s bs tx msg fence first extra ->
(forall r,List.In r sources ->Yas r=32 ->Yat extra r) ->
(forall b k,reserve b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n tx) ->
(forall h old,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
(forall r,List.In r old ->Yay s h r) ->forall r,List.In r old ->Yat reserve r) ->
exists hp old others,Yhn s hp(fun b k=>merge_protected bs tx extra b k \/reserve b k)bs tx arr old others /\
(forall v,YfM sources v ->YZy others v).
Proof.
intros owns bytes Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep Limits Prior.
destruct(YTm s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)
as(origin & registry & reg & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & Name & Size & (Live & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End & _ & ReadApart & _).
pose proof(YYu s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
pose proof(YQ4 s bs tx msg fence first owns(fun _ _=>False)extra
(Yd8 s bs tx msg fence first(fun b k=>owns b k \/False)owns(proj1 Reg)ltac:(intros b k[J|J];[exact J|contradiction]))Extra)as Combined.
destruct Reg as(_ & top & parts & records & zones & os & fs & ix & Pt & _ & Os & _ & Gr & Strong & _).
pose proof Combined as(hp & old & fresh & warm & H & A & Max & BL & _ & _ & _ & _ & Bs & Ts & Old & Fresh & _ & Group & ND & Bounds).
assert(Eh:hpt=hp)by(unfold Yo in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold Yo in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(Yr0 s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->Yay s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
set(Rgn:=fun b k=>merge_protected bs tx extra b k \/reserve b k).
assert(Inc:forall b k,merge_protected bs tx extra b k ->owns b k \/False \/extra b k).
{ intros b k[[(-> & ->)|(-> & ->)]|[(-> & ->)|J]];[now left|now left| |now right;right].
left;left;left;left;right;right;right;right;right;split;reflexivity. }
assert(Avoid:forall r,List.In r(old++fresh) ->Yat(Ydu sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1 & o2 & B1 & B2 & ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(Ya6 s hp hp r' row(proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(YaO s hp row ReadyRow)).
destruct Br as((_ & S1) & _);destruct SlotRow as(_ & S2);change(Yj s bs 72=panSem.Word(Yv r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->Ybb s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(Yeze start s bs tx sources hp o1 fresh St B1 Fresh R1)as(Gap & _).
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:YcS s hp(fun b k=>Rgn b k \/Ydu sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G & Apart).
split;[exact G|intros b k c l[[O|P]|S]Seg].
+ exact(Apart b k c l(Inc b k O)Seg).
+ apply in_app_or in I as[J|J];[exact(Prior hp old Old Rd r J b k c l P Seg)|].
destruct(YajF _ _ _ r Fresh J)as(spec & Ispec & ((_ & Slot) & _)).
pose proof(Fields spec(Yv r)Ispec Slot).
pose proof(Ytj s hp r c l G Seg).
destruct(Limits b k P)as(_ & _ & Cut);left;lia.
+ exact(Avoid r I b k c l S Seg).
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map Yv(old++fresh))).
{ rewrite map_app in ND;exact(proj1(YNg _ _ ND)). }
assert(Src:forall r,List.In r sources ->Yas r=32 ->Ybb s hp r /\w2n tx+72<=w2n(Yv r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B & Key & Str & Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min & Ak & An & Ao & _ & Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Away:forall r,List.In r sources ->Yas r=32 ->Yat Rgn r).
{ intros r I W b k c l J Seg.
destruct(Src r I W)as(Ready & Lo).
pose proof(Ytj s hp r c l Ready Seg).
destruct J as[J|P];[|destruct(Limits b k P)as(_ & _ & Cut);left;lia].
destruct J as[[(-> & ->)|(-> & ->)]|[(-> & ->)|E]].
- left;lia.
- left;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Sep r I W b k c l E Seg). }
assert(Wide:forall b k,Rgn b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k[O|P];[exact(Bounds b k(Inc b k O))|].
destruct(Limits b k P)as(Lb & Lk & Cut).
destruct(Bounds tx 72(or_introl OT))as(_ & _ & Hi);lia. }
destruct(YdGt s hp Rgn bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U
Wide K L T(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
Rows Fields Src Pair Away)as(others & Top & Cover).
exists hp,old,others;exact(conj Top Cover).
Qed.
End QbTK.

Module QcKp.
Import QayU QY Qad.
Import QcvF QbDy Qes.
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
Import QaA Qas Qyv QY QT QcD QbC QQ Qb4d QahL QtA QJ QRF QbTK Qx6 Qzi Qix QaR QN Qar QG QazM Qaz QsV QtB QrX QqW Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem Yeck {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(extra:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet) ->
Ydc s bs tx buf arr msg owns X ->
YTX s bs tx sources ->
Ylr s bs bo buf(Ydu sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YeL s bs arr ->YbT s tx ->
Yia s tx hp0 outer sources ->YhU s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd5 s bw) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
YZ s bs tx msg fence first extra ->
(forall r,List.In r sources ->Yas r=32 ->Yat extra r) ->
exists h rows peers oldOwn,
Yhn z h oldOwn bs tx arr rows peers /\
oldOwn(n2w 88:word 64)(w2n bs+80-88) /\
(forall b k,extra b k ->oldOwn b k) /\
(exists bound,YaYo z bs dir bound /\w2n bound<=w2n h /\
forall start,Yo s start ->w2n start<=w2n bound) /\
Ybhk z bs arr /\(forall later:word 64,w2n h<=w2n later ->Ys0 z h bs later rows peers).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep.
assert(Stable:Yqs s s bs tx sources).
{ destruct St as(h & os & fs & B & F0 & Ready & Away & _).
exists h,os,fs;refine(conj B(conj F0(conj Ready(conj Away _)))).
intros b len a Part Cell;reflexivity. }
destruct(Ydzz s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X
extra(fun _ _=>False)Reg Work Stable Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep
ltac:(intros b k Bad;contradiction)ltac:(intros h os Bl Rd r In b k c len Bad;contradiction))
as(hp & old & others & Top & Cover).
destruct(YeI8 s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw & Seed).
destruct(YgGg initial s z ret hp _ bs tx arr old others _ bw _ M At Top Seed Run)
as(h & rows' & peers & Final & All).
pose proof(YYu s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
destruct(YbKb s z ret Run)as(y & Route & Tail).
destruct(Ygoy initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret
hp _ old others _ bw _ M At Route Tail Room Begin Top Seed(Empty bw(proj1 Seed)))as(_ & (bound & Le & Frontier & Ceiling) & Late & _).
assert(Age:forall start,Yo s start ->w2n start<=w2n bound).
{ intros start H;pose proof(proj1 Top)as P.
unfold Yo in P,H;rewrite P in H;injection H as <-;exact Le. }
exists h,rows',peers,(fun b k=>merge_protected bs tx extra b k \/False).
split;[exact Final|split;[left;right;left;split;reflexivity|split;[|exact(conj(ex_intro _ bound(conj Frontier(conj(Ceiling h(proj1 Final))Age)))(conj Late All))]]].
intros b k J;left;right;right;exact J.
Qed.
End QcKp.

Module QaoR.
Import QayU Qad.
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
Import QaA Qas Qyv QY QT QcD QbC QQ Qb4d QahL QtA QJ QRF QbTK Qx6 Qzi Qix QaR QN Qar QG QazM Qaz QsV QtB QrX QqW Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcKp QfR QF9 Qaq.

Lemma Yc9B {F}(s:state 64 F)bs tx msg fence first packet bytes X:
YZ s bs tx msg fence first X ->X packet bytes ->96<=bytes ->
YZ s bs tx msg fence first(fun p k=>(p=packet /\k=96) \/False).
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds)Part Size.
exists h,os,fs,ws;do 13(split;[assumption|]).
specialize(Bounds packet bytes Part).
split;[split;[|exact Pairs]|split;[exact ND|intros b k[(-> & ->)|[]];lia]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|].
intros b k c l[(-> & ->)|[]]P.
specialize(Ap packet bytes c l Part P);unfold YS in *;lia.
Qed.

Theorem Yeci {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(extra:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet) ->
Ydc s bs tx buf arr msg owns X ->
YTX s bs tx sources ->
Ylr s bs bo buf(Ydu sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YeL s bs arr ->YbT s tx ->
Yia s tx hp0 outer sources ->YhU s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd5 s bw) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
YZ s bs tx msg fence first extra ->
(forall r,List.In r sources ->Yas r=32 ->Yat extra r) ->
96<=bytes ->(forall r,List.In r sources ->Yas r=32 ->w2n packet+96<=w2n(Yv r)) ->
exists h rows peers oldOwn,
Yhn z h oldOwn bs tx arr rows peers /\
oldOwn(n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96 /\
(forall b k,extra b k ->oldOwn b k) /\
(exists bound,YaYo z bs dir bound /\w2n bound<=w2n h /\
forall start,Yo s start ->w2n start<=w2n bound) /\
Ybhk z bs arr /\(forall later:word 64,w2n h<=w2n later ->Ys0 z h bs later rows peers).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep Size Late.
pose proof(Yc9B s bs tx msg fence first packet bytes owns(proj1 Reg)
(or_intror(conj eq_refl eq_refl))Size)as Packet.
pose proof(YQ4 s bs tx msg fence first(fun p k=>p=packet /\k=96) (fun _ _=>False)extra Packet Extra)as Together.
destruct(Yeck initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X _
Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Together)
as(h & rows' & peers & oldOwn & Top & Prefix & All & Ready).
{ intros r I Width b len c k[(-> & ->)|[[]|Part]]Piece.
- left;pose proof(Late r I Width).
pose proof(YqX s hp0 r c k(proj1(R r I Width))Piece);lia.
- exact(Sep r I Width b len c k Part Piece). }
exists h,rows',peers,oldOwn;split;[exact Top|split;[exact Prefix|split;[|split;[|exact Ready]]]].
- apply All;left;auto.
- intros b k J;apply All;right;now right.
Qed.
End QaoR.

Module Qmr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbwj Qsw QbM QawZ QaEW QaJ9 Qarl QfU Qb1 Qap QZ QU9 QYN Qah ProtectedGlobal Qa2 QY QcP QaA Qas Qbl Qad Qae Qac Qai QaB QaL Qab QN QT QJ Qaf QQ QG Qaa QU.
Import QbGc Qlq Qgp QlH QdJ Qaq Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qva QdJ Qar.
Definition YcO(area:word 64->N->Prop) (tx b:word 64)len:=
w2n b+len<=w2n tx /\area b len.

Lemma YbM7 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:
YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n tx).
Proof.
intros(h & ps & rs & zs & D & Snap & Ix & L & B & Regions & Pieces & Index & _).
exists h,ps,rs,zs;do 6(split;[assumption|]);split.
- intros b len P;exact(proj1(Pieces b len P)).
- intros item I R b len P;exact(proj1(Index item I R b len P)).
Qed.

Section RegionStores.
Variable area:word 64->N->Prop.
Local Lemma Yi5M {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->
Yo s hp ->Yo t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->
YnB t bs pl rows n bo arr tx log buf cell directory floor(YcO area tx).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Keep.
pose proof Tables as(h & old & fresh & warm & H & _ & _ & _ & TxFit & Low & High & First & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct C as(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
pose proof(proj1 Dir)as H;unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(Weak:YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exists hp,parts,records,zones;split;[exact Dir|split;[exact Snap|split;[exact Ix|split;[exact Floor|split;[exact Bound|split;[exact Regions|]]]]]].
split;[intros b len P;pose proof(proj1(proj1 Reads b len P));lia|].
intros item I R b len S;pose proof(proj1(proj1(proj2 Reads)item I R b len S));lia. }
pose proof(YegC s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Tables Weak Ptr Top D B Names Index Keep)as After.
apply(history_scan_region t bs pl rows n bo arr tx log buf cell directory floor _
(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ After)).
destruct Snap as(os & fs & Bl & Tr & Group & _).
destruct(Ix hp os fs Ptr Bl Tr Group)as(item & Name & _ & _ & Ready & _).
assert(Seed:YpX s directory(w2n tx)parts records zones item).
{ exists hp;split;[exact Dir|split;[|auto]];split.
- intros b len P;exact(proj1(proj1 Reads b len P)).
- intros i I R b len P;exact(proj1(proj1(proj2 Reads)i I R b len P)). }
assert(Frame:forall b len,Yea s hp directory parts records zones b len \/YV item b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len[P|P]a(L & R).
- pose proof(proj1(proj1 Reads b len P));apply Keep;[lia|left;lia].
- pose proof(proj1(proj1(proj2 Reads)item Name Ready b len P));apply Keep;[lia|left;lia]. }
destruct(YM6 s t directory _ _ _ _ _ hp hp Seed M Ptr Top(N.le_refl _)D B Names Index Frame)
as(final & Last & _ & _ & New).
exists final,parts,records,zones;split;[exact Last|].
exact(Yaqr s t hp final directory parts parts records zones _ item Dir Reads
(fun b len P=>Frame b len(or_introl P))Name Index Ready New).
Qed.

Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";Yae false].
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:YdJ child.
Hypothesis Fr:YG child.
Hypothesis Link:Yj en child 112=Word msg.

Local Lemma dispatch_catalog_message_frame(s t:state 64 F)p res depth:
forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->
reached YaF en p s ->
YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
YnB t bs pl rows n bo arr tx log buf cell directory floor(YcO area tx).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp & old & fresh & warm & Ptr & A & Hi & _ & _ & _ & MsgEnd & End & _).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(YbD k _(Ybw k depth)p(Check k In)s t _(YN _ _(proj1 M)_ _ At)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(Yi5M s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover(path_mapped _ _ _ _ M At)G Bound Ptr Top Domain Byte
(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.

Theorem YeyK(s t:state 64 F):
reached YaF en YnU s ->
YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->
evaluate(YnU,s)=(None,t) ->
YaR t bs tx msg fence first owns /\
YnB t bs pl rows n bo arr tx log buf cell directory floor(YcO area tx).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(YaGz en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.

Theorem YeyR(start s t:state 64 F)lower rv:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaF en ->
reached YaF en Yfn s ->
YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->
evaluate(Yfn,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YaR t bs tx msg fence first owns /\
YnB t bs pl rows n bo arr tx log buf cell directory floor(YcO area tx).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(YbGU start en s t lower child bs tx msg fence first owns rv
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(YRT start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.

End RegionStores.
End Qmr.

Module Qn2.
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
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qn8 QPc QOK QdU Qbx QcX.


Import Qnw Qlq Qmr QlH Qva Qgp.

Import QLR Qrh QmA QDz Qxe.

Definition YhE(s:S)(b:word 64)len:=
forall w item,YaA s w item ->forall c k,YV item c k ->YS b len c k.

Lemma Ychg(s:S)dir:
YI5 s dir ->Yaz5 s dir ->YhR s(YcO(YhE s)).
Proof.
intros(h & ps & rs & zs & ix & D & Name & Ready & Gap) (h0 & more & others & extras & Alt & Away)hp tab H A.
pose proof(proj1 D)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
rewrite(proj1(proj2 D))in A;injection A as <-.
destruct(Yafo s hp dir ps rs zs(w2n hp)D(N.le_refl _))as(B & I).
pose proof(proj1 Alt)as Ptr0;unfold Yo in Ptr0;rewrite H in Ptr0;injection Ptr0 as <-.
exists hp,more,(Ysr s hp dir),extras.
refine(conj(YJX s hp dir more others extras Alt)(conj _(conj _ _))).
- intros b len J;pose proof(YFP s hp dir more ps rs extras zs b len D J)as P;split;[exact(B b len P)|].
intros w item Live;exact(Gap w item Live b len(or_introl P)).
- intros q N R b len P;split;[exact(I q N R b len P)|].
assert(q=ix).
{ refine(Ya6 s hp hp q ix(YaO _ _ _ R)
(YaO _ _ _ Ready)_);rewrite Name in N;now injection N. }
subst q;intros w item Live;exact(Gap w item Live b len(or_intror P)).
- intros ad R k;pose proof(R _ _ _ Alt)as A0.
destruct Alt as(_ & _ & _ & _ & _ & [Lists _ _ _ _ Limit]).
refine(YCT s(extras ad k)_ ad _ _ _(Lists ad A0 k)).
intros b len Z;split;[exact(Limit ad k b len A0 Z)|].
intros w item Live c n Q;exact(Away w item Live c n Q ad k b len A0 Z).
Qed.

 
Lemma Ybov(s t:S)dir tx parts records zones ix w item:
YdE t dir(YcO(YhE s)tx) ->
YpX t dir(w2n tx)parts records zones ix ->
YaA s w item ->YbR t tx w item ->
YI5 t dir.
Proof.
intros(h & ps & rs & zs & D & B & I & _)(hp & Dir & _ & Name & Ready)Prior
(World & (_ & Slot) & _ & _ & R).
pose proof(proj1 D)as H;pose proof(proj1 Dir)as A;unfold Yo in H,A;rewrite H in A;injection A as <-.
exists h,ps,rs,zs,ix;refine(conj D(conj Name(conj Ready _))).
intros v q(top & _ & _ & _ & _ & W & (_ & SlotQ) & _ & _ & Rq)b len Read.
rewrite World in W;injection W as <-.
assert(q=item).
{ refine(Ya6 t top tx q item(YaO _ _ _ Rq)
(YaO _ _ _ R)_);rewrite Slot in SlotQ;now injection SlotQ. }
subst q;destruct Read as[P|P].
- exact(proj2(B b len P)w item Prior).
- exact(proj2(I ix Name Ready b len P)w item Prior).
Qed.

Lemma YaRa {F}(s:state 64 F)hp dir ps rs zs area:
YcF s hp dir ps rs zs ->Yax0 s rs area ->
YcF s hp dir ps rs(YFI zs(fun _ _=>area)).
Proof.
intros(H & Name & Minimum & Bounds & Index & [L R C A P B])Lists.
refine(conj H(conj Name(conj Minimum(conj Bounds(conj Index _)))));constructor.
- intros ad Known k;exact(YfFS s zs(fun _ _=>area)ad k(L ad Known k)(Lists ad Known k)).
- exact R.
- intros ad k b len Known[(v & n & Z & Low & High)_].
destruct(C ad k v n Known Z)as(x & size & Own & Start & End);exists x,size;split;[exact Own|lia].
- intros ad peer k b len Known Other[(v & n & Z & Low & High)_].
destruct(A ad peer k v n Known Other Z);unfold YS;lia.
- intros ad peer k j Known Other Ne b len q size[(v & n & Z & Low & High)_] [(w & m & Q & Start & End)_].
destruct(P ad peer k j Known Other Ne v n w m Z Q);unfold YS;lia.
- intros ad k b len Known[(v & n & Z & Low & High)_];specialize(B ad k v n Known Z);lia.
Qed.

Lemma YbDr(s t:S)dir tx w item:
YdE t dir(YcO(YhE s)tx) ->
YaA s w item ->YbR t tx w item ->
Yaz5 t dir.
Proof.
intros(h & ps & rs & zs & D & _ & _ & Lists)Prior(World & (_ & Slot) & _ & _ & R).
exists h,ps,rs,(YFI zs(fun _ _=>YcO(YhE s)tx)).
split;[exact(YaRa t h dir ps rs zs _ D Lists)|].
intros v q(top & _ & _ & _ & _ & W & (_ & SlotQ) & _ & _ & Rq)c k Seg ad j b n Known
[_(p & len & (_ & Gap) & Lo & Hi)].
rewrite World in W;injection W as <-.
assert(q=item).
{ refine(Ya6 t top tx q item(YaO _ _ _ Rq)
(YaO _ _ _ R)_);rewrite Slot in SlotQ;now injection SlotQ. }
subst q;destruct(Gap w item Prior c k Seg);unfold YS;lia.
Qed.
End Qn2.

Module QdCP.
Import Qn2.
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
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qn8 QPc QOK QdU Qbx QcX.


Import Qnw Qlq Qmr QlH Qva Qgp.

Import QLR Qrh QmA QDz Qxe.

Import Q7c Qf3.

 
Lemma YjFW(s t:S)dir ws item:
Y2Q s t dir ->
YaA s ws item ->YaA t ws item ->
Yaz5 s dir ->Yaz5 t dir.
Proof.
intros Pass Old New(hp & ps & rs & zs & D & Gap).
set(area:=fun b len=>forall c k,YV item c k ->YS b len c k).
assert(Seed:YdSd s dir area).
{ exists hp,ps,rs,zs;split;[exact D|].
destruct D as(_ & _ & _ & _ & _ & [Lists _ _ _ _ _]).
intros ad A k;refine(YCT s(zs ad k)area ad _ _ _(Lists ad A k)).
intros b len Z c n I;exact(Gap ws item Old c n I ad k b len A Z). }
destruct(Pass area Seed)as(h & a & r & z & Dir & L).
exists h,a,r,(YFI z(fun _ _=>area));split.
- exact(YaRa t h dir a r z _ Dir L).
- intros w q Q c k J ad i b n A[_(u & m & Safe & Lo & Hi)].
destruct(live_cache_unique t ws item w q New Q)as(-> & ->).
destruct(Safe c k J);unfold YS;lia.
Qed.
End QdCP.

Module QckE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qh0 Qn8 Quz Qn7 QZ QtA Qcn Qac QbW QmF QN Qaq Qar Qi4 QqW Qad Qcb QcX.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.

Definition YeJk(start t:state 64 HostMemory.HostMemory) (bs arr packet:word 64):=
(exists hp world item,Yo t hp /\Yba start world /\
YbR t hp world item /\Yb7 t world bs /\
forall b len,YV item b len ->
w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b /\
YtS t bs(fun old=>forall r,List.In r old ->
forall c k,YV r c k ->YS b len c k))) /\
forall h world q,Yo t h ->YbR t h world q ->
forall b len,YV q b len ->~YA b len(packet+n2w 40)%w.

 
Lemma YeI6(start s t w:state 64 HostMemory.HostMemory)bs pl msg tx arr hp old others(owns:word 64->N->Prop)ws item(packet:word 64):
88<=w2n pl ->w2n arr+128<=w2n msg+176 ->
w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->
Yba start ws ->FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->
YgI s ws bs pl msg(Ydz msg item)item ->
(forall b len,Ydz msg item b len ->YS b len packet 96) ->
owns(n2w 88:word 64)(w2n bs+80-88) ->
(forall b len,Ydz msg item b len ->owns b len) ->
memaddrs t=memaddrs s ->be t=be s ->Yb0 owns s t ->
Yl w=Yl t ->Yhn w hp owns bs tx arr old others ->
YeJk start t bs arr packet.
Proof.
intros Low Floor Before End Work W Data Gap Early High Dom Byte Keep Frame Top.
destruct Top as(Hw & A & Cap & Bs & Ts & Bl & Tr & Rd & Gr & ND & Ap & Bounds & _ & _ & _ & OB & OT).
assert(H:Yo t hp).
{ change(Yo(Yl t)hp);rewrite <-Frame;exact Hw. }
assert(New:YgI t ws bs pl msg(Ydz msg item)item).
{ refine(Y82 s t ws bs pl msg _ item Low Dom Byte _ _ Data).
- intros p k a J;exact(Keep p k a(High p k J)).
- intros a L U;apply(Keep _ _ a Early);unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
pose proof(YVa t ws bs pl msg _ item hp New W
ltac:(pose proof(Bounds bs 80 OB);lia)
(fun p k J=>proj2(proj2(Bounds p k(High p k J)))))as Cache.
destruct New as(_ & Placed & _ & _ & _ & _ & Loc & _).
split.
- exists hp,ws,item;refine(conj H(conj Work(conj Cache(conj Placed _)))).
intros b len Seg;destruct(Loc b len Seg)as[(_ & L)|Late];[now left|right;split;[lia|]].
apply(Ypa w t bs _(eq_sym Frame)).
intros top xs Bind Ready r I c k Sg.
assert(E:xs=old).
{ refine(Yg8 w top hp bs _ xs old Bind Bl _ _).
- intros q Iq;exact(YaO w top q(Ready q Iq)).
- intros q Iq;exact(YaO w hp q(Rd q Iq)). }
subst xs;exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len c k(High b len(conj Seg Late))Sg).
- intros h world q P(Name & (_ & Slot0) & _ & _ & R0)b len Seg Cell.
destruct Cache as(_ & (_ & Slot) & _ & _ & R).
rewrite W in Name;injection Name as <-.
rewrite Slot in Slot0;injection Slot0 as Addr.
assert(E:item=q)by exact(Ya6 t hp h item q(YaO _ _ _ R)(YaO _ _ _ R0)Addr).
subst q;unfold YA in Cell;rewrite Yq in Cell by lia.
destruct(Loc b len Seg)as[(_ & L)|Late];[lia|].
specialize(Gap b len(conj Seg Late));unfold YS in Gap;lia.
Qed.
End QckE.

Module QdCQ.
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
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qn8 QPc QOK QdU Qbx QcX.


Import Qrh Qnw QAh Qd2 Quz.

 
Lemma YhSP(s:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes ws item c k:
YxM s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YI5 s dir ->YaA s ws item ->YV item c k ->
YxM s bs pl rows n bo arr tx log buf cell dir floor c k.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & _)
(top & ps & rs & zs & ix & D & N & R & Gap)Live Seg.
assert(top=hp)by(pose proof(proj1 D)as A;unfold Yo in A,H;rewrite H in A;now injection A);subst top.
assert(ix=index).
{ refine(Ya6 s hp hp ix index(YaO _ _ _ R)
(YaO _ _ _ Ready)_);rewrite Name in N;now injection N. }
subst ix.
assert(Sub:forall v,Ysr s hp dir v ->records v)by(intros v V;exact(V _ _ _ Dir)).
assert(Shrink:forall p len,Ycr parts records zones p len ->
Ycr parts(Ysr s hp dir)zones p len).
{ intros p len(C & A & Z);split;[exact C|split].
- intros v V;exact(A v(Sub v V)).
- intros v j q l V;exact(Z v j q l(Sub v V)). }
exists hp,parts,(Ysr s hp dir),zones,old,fresh,index.
split;[exact H|split;[exact(YJX _ _ _ _ _ _ Dir)|]].
split;[exact B|split;[exact T|split;[exact Group|split;[exact Strong|split]]]].
- intros r I b len P;exact(Shrink b len(Sep r I b len P)).
- split;[exact Name|split;[exact Width|split;[exact Start|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split]]]]]].
+ intros b len P;exact(Shrink b len(Safe b len P)).
+ split.
* destruct Floor as(L & A & Z);split;[exact L|split].
-- intros ad V;exact(A ad(Sub ad V)).
-- intros ad j b len V;exact(Z ad j b len(Sub ad V)).
* split;[exact Bound|split].
-- destruct Regions as(C & A & E & G & I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ A)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
-- split;intros b len P;refine(Gap ws item Live b len _ c k Seg).
++ left;exact(YFP _ _ _ _ _ _ _ _ _ _ D P).
++ now right.
Qed.


Lemma YjqF(s:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes ws msg X item:
YxM s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
YgI s ws bs pl msg X item ->
(forall c k,Ydz msg item c k ->
YxM s bs pl rows n bo arr tx log buf cell dir floor c k) ->
YI5 s dir.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & _ & _ & _ & _ & _ & Name & _ & Start & Ready & _ & _ & _ & Floor & _)
Low Above W Data Frames.
exists hp,parts,(Ysr s hp dir),zones,index.
refine(conj(YJX _ _ _ _ _ _ Dir)(conj Name(conj Ready _))).
intros w q Live b len Read c k Seg.
pose proof(YbkB s ws bs pl msg X item W Data w q Live)as ->.
pose proof Data as(_ & _ & _ & _ & _ & _ & Loc & _).
destruct(Loc c k Seg)as[(_ & Small)|High].
- right;destruct Read as[P|I].
+ pose proof Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(Yun s hp dir parts records zones floor Lists Floor b len(YFP _ _ _ _ _ _ _ _ _ _ Dir P));lia.
+ pose proof(Yc1 s hp index b len Ready I);lia.
- destruct(Frames c k(conj Seg High))as(top & ps & rs & zs & _ & _ & ix & Ptr & D & _ & _ & _ & _ & _ & N & _ & _ & R & _ & _ & _ & _ & _ & _ & Gap & GapI).
assert(top=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
destruct Read as[P|I].
+ exact(Gap b len(YFP _ _ _ _ _ _ _ _ _ _ D P)).
+ assert(ix=index).
{ refine(Ya6 s hp hp ix index(YaO _ _ _ R)
(YaO _ _ _ Ready)_);rewrite Name in N;now injection N. }
subst ix;exact(GapI b len I).
Qed.
End QdCQ.

Module QdCR.
Import QYY.
Import QYS QYJ.
Import QaoR QuY.
Import Q7c.
Import QqZ QLR QdCP Qf3.
Import QKU.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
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
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

Import QtA Qeu QNj QPz QgA Qaz.

Import QaTi QajG Qr3 QrX Qb4c QqW.

Import QMQ Qatu QbKD QtB Qayq QcD.

Import Qb4d QbDy QaR QEb QwS Qk2 Qad.

Import QazM Qyv QsV Qzi Qagz QbW Qa4 Qc3X QalG QwY Qvu Qac QZ QGa.

 
Import Qi4.
Import QcvF Qaro QaA QbC Qas QfG Qix.
Import QahL.
Import Qg6.
Import QckE Qc4J QbpN Quz QaP2 QHF Qah Qmd Qcn.
Import Qes Qan QdCQ Qnw QcH Qn8 QAh.
Import QZl Qahu Q0S QE4 QRO.
Theorem YhRd(initial b next en z t:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)en ->
Yl en=Yl next ->evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
Yl t=Yl z ->
(exists Z,Ykf next bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
Yawe next bs pl tx msg fence first(Ydlp Z sources) /\
YhU next hp0 sources Z /\Yia next tx hp0 outer sources /\
Ydc next bs tx buf arr msg owns Z /\YTX next bs tx sources /\
Ylr next bs bo buf(Ydu sources)) ->
YnL b bs bo arr tx buf lo next ->
(forall a,YA tx 72 a ->memory next a=memory b a) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YbT b tx ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
(forall r,List.In r sources ->Yas r=32 ->w2n packet+96<=w2n(Yv r)) ->
96<=w2n stop-w2n packet ->
(forall bw,Yj next bs 32=panSem.Word bw ->Yd5 next bw) ->
w2n packet+96<=dimword 64 ->w2n buf+64<=w2n tx ->Ylq next dir /\Yl6 next msg /\YatW next bs ->
((forall ws,FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->Yba initial ws) ->
YeJk initial t bs arr packet /\exists directory,Ylq t directory /\YEi t bs /\(YcuC t bs arr packet /\YdLZ t bs arr packet buf) /\(forall world q,YaA t world q ->YiD bs buf q)) /\
YeL t bs arr /\Yb0(YBh bs arr)next t /\
(YcB en bs ->YcB z bs) /\
YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)z /\
forall a,(88<=w2n a /\w2n a+8<=w2n bs) \/YgB pl bo a ->memory z a=memory en a.
Proof.
intros owns Room M At E Run Exit(X & Loop & (Lpl & ws0 & item & W0 & Data & Runtime) & R & D & W & St & Peer) (Protected & Rows & _)Tx Order Front Low Before Fit K L T Fields Floor Pair Late SizePacket Empty Limit BufEnd((Layout & Zones) & Headers & Storage).
pose proof(Y3y next en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp & os & fs & ws & _ & _ & _ & _ & TF & _ & _ & _ & _ & Ts & _).
assert(FieldsE:YbT en tx).
{ apply(Yhg b en tx Fields).
intros spec I;pose proof(YBv spec I).
transitivity(Yj next tx(record_offset spec));[exact(f_equal(fun x=>Yj x tx(record_offset spec))E)|].
unfold Yj;apply Tx;unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,Yj en bs 32=panSem.Word bw ->Yd5 en bw).
{ change(forall bw,Yj(Yl en)bs 32=panSem.Word bw ->Yd5(Yl en)bw);now rewrite E. }
pose proof(Yk1N next bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X Loop)as Pkt.
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & High).
assert(Away:forall r,List.In r sources ->Yas r=32 ->Yat(Ydz msg item)r).
{ intros r I Wd p k c l J Seg.
destruct(proj2(High p k J)c l(ex_intro _ r(conj I(conj Wd Seg))))as[AwayL|AwayR];[now right|now left]. }
destruct(Yb3I initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(Ydz msg item)
Room M At(proj1 En) (YyA next en bs tx buf arr msg owns X E W)
(Ya0q next en bs tx sources E St)(YUe next en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T(Ypa next en bs _ E Rows)FieldsE
(YKW next en tx hp0 outer sources D(YCo next next en tx E(YSI next tx))Ts)
(YRe next en hp0 sources X E R)Floor Pair EmptyEn Run
(Yui next en bs tx msg fence first _ E Runtime)Away)as(Intervals & (region & Inc & Keep & End) & Final & Words & IndexResult & CatalogResult & Carry & IxTrace & Early).
assert(Extended:forall a,(88<=w2n a /\w2n a+8<=w2n bs) \/YgB pl bo a ->memory z a=memory en a).
{ intros a[Lo|Old];[|exact(Early a Old)].
refine(Keep(n2w 88)(w2n bs+80-88)a(Inc _ _(or_intror(or_introl(conj eq_refl eq_refl))))_).
unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
pose proof(conj IndexResult(conj CatalogResult Extended))as Route.
split.
{ intros Work.
destruct End as(w & h & old & others & Fw & Top).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Wt:FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws0)).
{ rewrite(f_equal(@globals 64 HostMemory.HostMemory)Exit:globals t=globals z).
rewrite(Yao _ _(proj1 decoder_keeps_ws)(Yh guestFn_merge_tx_into_block,en)
(YN _ _(proj1 M)_ _ At)ltac:(vm_compute;reflexivity)_ _ Run).
cbn[snd];rewrite(f_equal(@globals 64 HostMemory.HostMemory)E:globals en=globals next);exact W0. }
pose proof(proj1(proj1 En))as(h0 & os0 & fs0 & ws1 & _ & _ & _ & BT0 & TF0 & FM0 & _).
split.
2:{ exists dir;
pose proof(YYu en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(Yd7 en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 En)))as Begin.
pose proof(Yv1 next ws0 bs pl msg _ _ item Data(fun p k J _=>J))as Small.
pose proof Runtime as(hCache & os1 & fs1 & warm & Ptr & A & Cap & Bl & Tl & Fm & Mf & Fh & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Live:YaA next ws0 item).
{ exists hCache;split;[exact Ptr|split;[exact A|split;[exact Cap|split]]].
- pose proof(proj1(Work _ Wt))as Bound;change(w2n YF)with 2701132496 in Bound;unfold sourceBase;lia.
- exact(YVa next ws0 bs pl msg _ item hCache Small W0 ltac:(lia)
(fun p k J=>proj2(proj2(Bounds p k J)))). }
assert(Wz:FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws0)).
{ rewrite <-(f_equal(@globals 64 HostMemory.HostMemory)Exit:globals t=globals z);exact Wt. }
assert(DataZ:YgI z ws0 bs pl msg(Ydz msg item)item).
{ refine(Y82 next z ws0 bs pl msg _ item Lpl
(eq_trans Dom(f_equal(@memaddrs 64 HostMemory.HostMemory)E))
(eq_trans Byte(f_equal(@be 64 HostMemory.HostMemory)E))_ _ Small).
+ intros p k a J C;exact(eq_trans(Keep p k a(Inc _ _(or_intror(or_intror J)))C)(f_equal(fun x=>memory x a)E)).
+ intros a L0 U;transitivity(memory en a);[|exact(f_equal(fun x=>memory x a)E)].
apply(Keep _ _ a(Inc _ _(or_intror(or_introl(conj eq_refl eq_refl))))).
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
}
assert(LiveZ:YaA z ws0 item).
{ pose proof Top as(Hz & AlignZ & CapZ & _ & _ & _ & _ & _ & _ & _ & _ & BoundsZ & _ & _ & _ & OBz & _).
exists h;split;[change(Yo(Yl z)h);rewrite <-Fw;exact Hz|].
refine(conj AlignZ(conj CapZ(conj _ _))).
- pose proof(proj1(Work _ Wt))as Bound;change(w2n YF)with 2701132496 in Bound;unfold sourceBase;lia.
- exact(YVa z ws0 bs pl msg _ item h DataZ Wz
ltac:(pose proof(BoundsZ bs 80 OBz);lia)
(fun p k J=>proj2(proj2(BoundsZ p k(Inc _ _(or_intror(or_intror J))))))). }
split;[|split;[|split]].
3:{ destruct(Yeci initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(Ydz msg item)
Room M At(proj1 En) (YyA next en bs tx buf arr msg owns X E W)
(Ya0q next en bs tx sources E St)(YUe next en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T(Ypa next en bs _ E Rows)FieldsE
(YKW next en tx hp0 outer sources D(YCo next next en tx E(YSI next tx))Ts)
(YRe next en hp0 sources X E R)Floor Pair EmptyEn Run
(Yui next en bs tx msg fence first _ E Runtime)Away SizePacket Late)
as(regHp & regRows & regPeers & regOwn & RegTop & RegLow & RegPacket & RegMore & Frontier & Registry).
split.
2:{ intros sys top Htop Mark MarkIx NameSys Grow DomSys ByteSys Write world q Q.
pose proof(Yqb z t ws0 item LiveZ(f_equal(@Yx HostMemory.HostMemory)Exit)
(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal(@be 64 HostMemory.HostMemory)Exit))as LiveT.
destruct(live_cache_unique t ws0 item world q LiveT Q)as(-> & ->).
assert(Hreg:Yo t regHp).
{ change(Yo(Yl t)regHp);rewrite Exit;exact(proj1 RegTop). }
unfold Yo in Hreg,Htop;rewrite Hreg in Htop;injection Htop as <-.
pose proof(YgoN initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
Room M At(proj1 En) (YyA next en bs tx buf arr msg owns X E W)
(Ya0q next en bs tx sources E St)(YUe next en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T(Ypa next en bs _ E Rows)FieldsE
(YKW next en tx hp0 outer sources D(YCo next next en tx E(YSI next tx))Ts)
(YRe next en hp0 sources X E R)Floor Pair EmptyEn Run
(YKV next en bs tx buf arr E Protected)
(YaD0 next en msg E Headers))as Identity.
pose proof(Yv1 next ws0 bs pl msg _ X item Data(fun p k J _ =>proj1(High p k J)))as CacheX.
destruct(YhC2 next en z t sys bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X ws0 item regHp regOwn regRows regPeers
Loop W CacheX Storage E Identity Exit Mark RegTop RegPacket ltac:(lia)Frontier Grow
(eq_trans DomSys(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit))
(fun a Bound Ne=>eq_trans(Write a Bound Ne)(f_equal(fun x=>memory x a)Exit)))
as(Floors & registry & regions & hpA & _ & _ & Archive).
split;[exists pl,registry,regions;exact Archive|].
exists initial,next,en,z,sys,ret,pl,rows,n,bo,tx,log,cell,dir,floor,packet,stop,msg,fence,first,hp0,outer,sources,X,ws0,regHp.
cbv zeta.
do 28(split;[assumption|]).
split;[reflexivity|split;[exact(proj1 RegTop)|]].
split.
{ exact(YBD next en sys(YFa next en E)
(YBD en z sys IxTrace
(YBD z t sys(YFa z t Exit)MarkIx))). }
split;[exact Storage|split;[exact Headers|split]].
{ exact(Yb9Z next en sys(Yc7J next en E)
(Yb9Z en z sys Identity
(Yb9Z z t sys(Yc7J z t Exit)Mark))). }
split.
{ rewrite NameSys.
change(FLOOKUP(globals(Yl t))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite Exit.
pose proof CatalogResult as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & NameAfter & _) & _).
exact NameAfter. }
split.
- intros p HeapOld;split;[exact(Floors p HeapOld)|].
destruct Frontier as(bound & _ & MaxOld & Age).
refine(N.le_trans _ _ _ _ MaxOld);apply Age.
change(Yo(Yl en)p);now rewrite E.
- refine(conj Grow(conj(eq_trans DomSys(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit))
(conj(eq_trans ByteSys(f_equal(@be 64 HostMemory.HostMemory)Exit))_))).
intros a Bound Ne;exact(eq_trans(Write a Bound Ne)(f_equal(fun x=>memory x a)Exit)). }
refine(Yj05 t z regHp regRows regPeers regOwn tx ws0 item bs pl arr msg packet
Exit _ _ RegTop RegLow RegPacket RegMore Registry).
- exact(Yqb z t ws0 item LiveZ(f_equal(@Yx HostMemory.HostMemory)Exit)
(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal(@be 64 HostMemory.HostMemory)Exit)).
- destruct DataZ as(_ & _ & _ & _ & _ & _ & Loc & _);exact Loc. }
3:{ intros world q Q.
pose proof(Yqb z t ws0 item LiveZ(f_equal(@Yx HostMemory.HostMemory)Exit)
(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal(@be 64 HostMemory.HostMemory)Exit))as LiveT.
destruct(live_cache_unique t ws0 item world q LiveT Q)as(-> & ->).
exact(Yk0I z ws0 bs pl msg _ item buf ltac:(lia)DataZ). }
2:{ apply(Yhbt z t bs Exit).
refine(YjFO initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
Room M At(proj1 En) (YyA next en bs tx buf arr msg owns X E W)
(Ya0q next en bs tx sources E St)(YUe next en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T(Ypa next en bs _ E Rows)FieldsE
(YKW next en tx hp0 outer sources D(YCo next next en tx E(YSI next tx))Ts)
(YRe next en hp0 sources X E R)Floor Pair EmptyEn Run
(YKV next en bs tx buf arr E Protected)
(YaD0 next en msg E Headers) (Yhbv next en bs E Storage)
ws0 item _ LiveZ).
exact(Yqb next en ws0 item Live(f_equal(@Yx HostMemory.HostMemory)E)
(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)). }
apply(Ybol z t dir Exit);split.
2:{ exact(YjFW next z dir ws0 item(fun area R0=>Carry area(YbVy next en dir E area R0))Live LiveZ Zones). }
destruct Route as(_ & (_ & FinalCatalog) & _).
refine(YjqF z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)
ws0 msg(Ydz msg item)item FinalCatalog Order Front Wz DataZ _).
intros c k J;apply(Intervals c k J(proj2 J)).
exact(YhSP en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)ws0 item c k
(proj2 Begin)(layout_same next en dir E Layout)
(Yqb next en ws0 item Live(f_equal(@Yx HostMemory.HostMemory)E)
(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)) (proj1 J)). }
refine(YeI6 initial next t w bs pl msg tx arr h old others region ws0 item packet
Lpl ltac:(lia)ltac:(lia)Limit(Work _ Wt)Wt
(Yv1 next ws0 bs pl msg _ _ item Data(fun p k J _=>J))
(fun p k J=>Pkt p k(proj1(High p k J))) (Inc _ _(or_intror(or_introl(conj eq_refl eq_refl))))
(fun p k J=>Inc p k(or_intror(or_intror J)))_ _ _(eq_trans Fw(eq_sym Exit))Top).
- exact(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(eq_trans Dom(f_equal(@memaddrs 64 HostMemory.HostMemory)E))).
- exact(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Exit)(eq_trans Byte(f_equal(@be 64 HostMemory.HostMemory)E))).
- intros p k a J C;exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Keep p k a J C)(f_equal(fun x=>memory x a)E))). }
split;[exact(Ypa z t bs _ Exit Final)|split;[|exact Route]].
intros base len a G C.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Words base len a G C)(f_equal(fun x=>memory x a)E))).
Qed.
End QdCR.

Module QcbO.
Import QYS.
Import QuY.
Import QqZ QcH.
Import QbpN QfR.
Import Qbuh Qn8 Quz QZ Qi4.
Import QbnA Q6F.
Import QapK Qew QU.
Import QE4 QRO QlT.
Import Qc3O Qix Qbz4 Qaro QbH.
Import QsV.
Import QWn.
Import Qawp Q4N Q8q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Qvv Qfn Q9f QaPi QTc QaLJ QaKd Qvd Qew Qcs Qan Qai QaW QeY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QaNy QaP3.
Import panLang.
Import QaYY QT3 QcE Qf2 Qah QQA Qvv QUI Qbx QaO Qn4 QdV Qbm QbI QaT Qa9 QaP.
Local Abbreviation scan_loop:=(While outer_guard Ydw).
Import QAO QKU.
Import QyA QNs QbT QaG Qar Qaq Qad Qf8.

Import Qa1d Qa1Y Qbco QwS QAk QsV Q9f QaR Qix.

 

Import Q9o.
Import QaQz.
Import QapK.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
Import list.
Import pan_commonProps.
Import Qaz Qb7 Qck QeC Qan.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import QT QU Qck QaD Qge QdL QQ Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.
Import Qbf Qa9 Qcq QcV QaT Qa4.
Import Qba Qafv QeY Qth Qah.
Import Qvd Q3n.
Import QbC QaA ProtectedGlobal Qab QIq QaA5 QiI.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qalt Qac1 QiW Qei Q9f Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.
Import Qu7 Qba1.
Import QaQD.
Import QbDx QwS Qare Qa1X QaR Qix.

Import QGa QbYL Qcvt QbKC QaVs QqW Qaz.
Import QbHb QwY Qvv.
Import Qvu QtB QrX.


Import Qyn Qcvu Q9o Qyv QK0 Qbb Qbm QbW Qar QY.
 
Import QazM Qcvv Qc3R QaBI Qc3W QVV Qc3Y QzP QuV Qoc QlT QEJ Q4N Qv9 Qeu QcD.
Import Qr3 Qatu.
Import QtA QgA Qi4 QZ.
Import QbgF QOK QbO6 Qa64.
Import QaPm QdCO.
Import QdCR.
Import Qg6.
Import QckE Qcn.
Import Qnw.
Import QZl.
Definition YbJ0(start sys t:state 64 HostMemory.HostMemory)bs arr packet :=
(forall ws,FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->Yba start ws) ->
YeJk start t bs arr packet /\exists dir,Ylq t dir /\YEi t bs /\YcuC t bs arr packet /\
forall buf,FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->
YdLZ t bs arr packet buf /\forall w q,YaA t w q ->YiD bs buf q.

Theorem YgHx input ctxt s0 k out(sys en t tailfin:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address(wanted:word 64->Prop):
let seed:=YXz en dir buf packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/YgB pl bo a) ->
sourceBase<=w2n msg ->Tables en ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA en msg ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->
YjJ en bs tx buf arr ->YeL en bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk en ->
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->w2n bo+72<=floor ->
let P:=fun t=>YatG bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)t(w2n packet+96)in
((exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil) \/
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(YoH,ep)=(None,fin) /\Yl tailfin=Yl fin) ->
let bytes:=w2n stop-w2n packet in
YZ tailfin bs tx msg fence first owns ->
96<=bytes ->w2n msg+176<=w2n packet ->
memaddrs en=memaddrs tailfin ->be en=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory en a=memory tailfin a) ->
(forall k,List.In k YqA ->FLOOKUP(globals en)k=FLOOKUP(globals tailfin)k) ->
YEc en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
Yj en dir 24=Word(n2w 0) ->
Ybx tailfin msg ->
YbT tailfin tx ->Ywa tailfin bs ->
evaluate(Ybk,en)=(None,t) ->
exists b final hp0 outer sources,
reached Ybk en YbG b /\
evaluate(YbG,b)=(None,final) /\Yl b=Yl en /\
Yia b tx hp0 outer sources /\
((exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil) ->sources=nil) /\
(forall r,List.In r sources ->Yas r=32 ->cache_safe_row tailfin r) /\
(
(wanted(pl+n2w 48)%w /\
Yawe b bs pl tx msg fence first seed /\
forall(_:exists v,YfM sources v),
Ya9b b bs pl msg sources /\
forall mid,reached YbG b YbX mid ->
let Loop:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\YjJ u bs tx buf arr) /\YbA u msg) /\Ymn b u tx wanted /\Ykj mid u tx in
(forall s X,reached YbX mid(Yh guestFn_idx_start_storage)s ->Done s ->Yl6 s msg ->Loop X s ->Ydc s bs tx buf arr msg owns X ->YUY mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->YmU s tx addr) ->
YTO start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuO s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Loop(Ygy s t X)t ->Ydc t bs tx buf arr msg owns(Ygy s t X) ->
YhU t hp0 sources(Ygy s t X) ->
YUY mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygy s t X)sources)) ->
YbJ0 start sys t bs arr packet /\(YcB en bs ->YcB t bs) /\
YeL t bs arr /\YbIc en t bs bo /\YnL b bs bo arr tx buf lo final /\Ymn b final tx wanted /\
((forall a,YgB pl bo a ->wanted a) ->
YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)t /\
(forall a,wanted a ->memory t a=memory en a))).
Proof.
intros seed owns Reg Tables D start Base Root Sys KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg
(X & Ext & RegE & Work)KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
SysR SiteS BufKey BsKey BoFloor Live Ret bytes Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Run.
destruct(YgHT tailfin en bs tx msg fence first owns packet bytes Rt(or_intror(conj eq_refl eq_refl))Len Packet Keep Fields0 Em0)as(Fields & Em).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Sys)as At.
destruct(Y14 en t(YN _ _(proj1 M)_ _ At)Run)as(b & final & x & z & rv & Build & BRun & Frame & Merge & Ex & Eval & Exit & Time).
destruct(Yg3w tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address(cache_safe_row tailfin)
Ret Rt Len Packet Hi Dom Byte Keep Keys Cat Zero Warm Frame)as(hp0 & outer & sources & HeapB & WarmB & FitB & Nil & SafeRows & Floor & Pair & Dir & Rows & Inside & Seed).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Frame|split;[exact Dir|split;[exact Nil|split;[exact(fun r I B=>proj1(SafeRows r I B))|]]]]]].
intros Sites.
pose proof(YaN _ _ _ _ Build)as Ct;rewrite Run,BRun in Ct;cbn[snd]in Ct.
assert(Init:Tables b).
{ exists X;split;[exact Ext|split;[exact(Yav5 en b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Frame RegE)|exact(YyA en b bs tx buf arr msg owns X Frame Work)]]. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
destruct(Yki8 input ctxt s0 k out sys en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed hp0 outer sources(w2n hp0-w2n fence)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init ltac:(now rewrite G)ltac:(now rewrite G)
L F I Before Hi Align(Ynm en b msg Frame Stable)Words U P(N.le_trans _ _ _ Cut Ct)
(YKV en b bs tx buf arr Frame Cb)(Ypa en b bs _ Frame Rb)BoArr88 ArrBuf ArrFloor
SysR SiteS BufKey BsKey BoFloor(YaTw en b bs Frame Em)Dir Rows Inside WarmB FitB Seed(YflM en b bs pl rows n bo arr tx log buf cell dir floor fence Frame Cat)
ltac:(intros q Q;unfold Yo in Q,HeapB;rewrite HeapB in Q;injection Q as <-;lia)Sites BRun)as(Post & Link & Carry & Tx & Obs & ScanLayout).
assert(Empty:Ywa final bs).
{ destruct Post as(Z & _ & _ & _ & _ & _ & St & _);exact(Ye9W final bs tx sources St). }

assert(FB:YbT b tx).
{ change(YbT(Yl b)tx);now rewrite Frame. }
unfold lo in L;change(w2n YF)with 2701132496 in L.
destruct(YhRd start b final x z t rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo
Packet M(Yn _ _ _ _ _ _ At Merge)Ex Eval Exit Post Carry Tx ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)FB Floor Pair(fun r I B=>proj2(SafeRows r I B))Len Empty ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)Hi ScanLayout)as(Cache & Result & Gap & MergeIndex & End & Rest).
split;[|split].
{ intros WorkAt;destruct(Cache WorkAt)as(Back & tab & LayoutEnd & HeaderEnd & (Saved & Pending) & BoundEnd).
split;[exact Back|exists tab;split;[exact LayoutEnd|split;[exact HeaderEnd|split;[exact Saved|]]]].
intros other NameOther;rewrite BufKey in NameOther;injection NameOther as <-;exact(conj Pending BoundEnd). }
{ intro Index.
exact(YmT z t bs Exit(MergeIndex(YmT final x bs Ex(Link(YmT en b bs Frame Index))))). }
split;[exact Result|split;[exact(YdzX en b final t bs bo arr tx buf lo Frame Carry Gap L BsKey BO BoArr88)|split;[exact Carry|split;[exact Obs|]]]].
intros All.
split;[exact(Y3s z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit End)|].
intros a W;change(memory(Yl t)a=memory(Yl en)a);rewrite Exit,<-Frame.
exact(eq_trans(Rest a(Selected a W))(eq_trans(f_equal(fun st=>memory st a)Ex)(proj2 Obs a W))).
Qed.
End QcbO.

Module Qbuu.
Import Qan.
Import QdL.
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
Import Qaq Qad QZ Qar QG QQ QJ QU.
Open Scope N_scope.
Import QaR QAh Qa9 Qbm Qbb.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qan.
Import Qar Qa9 Qaq Qad.
Import Qa4 QU QQ QJ.
Import Qbf QaR Qbb Qbm Qcq.
Import Base.
Import words alignment.
Import QU QZ QQ QJ Qaq Qad.
Import Qbf Qa9 Qbb Qbm Qcq Qa4 QaR.

Import QAh.
Import QdL.
Import QbpM QqW.
Import QmF.
Import QaPj Qabe Qdw Qai.
 

Import QbW Qg6 Qjc QaO QeE Qb5 QaT QaG QY.
Theorem YdFI {F}(start s t:state 64 F)lower rv bs tx packet(stop:word 64)msg fence first(owns:word 64->N->Prop):
w2n YF<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start Yon s ->
Ya s(strlit "out")packet ->
evaluate(Yon,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YZ s bs tx msg fence first owns ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
YcB s bs ->YcB t bs.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Msg Ext Own R.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & Block & _ & _ & Group & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:YsP hp).
{ unfold YsP;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YaLr start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).

destruct R as(h & item & P0 & (D & Cell) & R & W).
unfold Yo in H,P0;rewrite H in P0;injection P0 as <-.
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block In)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite ListEq;apply in_elt).
destruct(proj1 Group q I)as(Ready & Apart).
assert(E:item=q).
{ apply(Ya6 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaC record_offset]in Q;congruence. }
subst item.
assert(Off:w2n(packet+n2w 40)%w=w2n packet+40)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
exists top,q;split;[exact Top|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- assert(Slot:w2n(bs+n2w 72)%w=w2n bs+72)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
unfold Yj in *;rewrite Write;[exact Cell|lia|intros Eq;rewrite Eq in Slot;lia].
- apply(YpT t hp top q(proj1 Span));apply(Yed s t hp q R Dom Byte).
intros b len x Seg[L End].
pose proof Ready as(Base0 & Width & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Base0 Wide b len Seg)as(_ & _ & Roof).
pose proof(Apart packet _ b len Own Seg)as A.
unfold YS in A;apply Write;[lia|intros ->;lia].
Qed.
End Qbuu.

Module QcbP.
Import Q5q Qlj Qdj Qcs Qvv.
Import QbpN QfR.
Import Qbuh Qn8 Quz QZ Qi4.
Import QbnA Q6F.
Import QapK Qew QU.
Import QE4 QRO QlT.
Import QN.
Import Qaf.
Import QbKr QbKs QaDs Qbza Qft.
Import Qb2 Qb7.
Import Qbz4.
Import QsV.
Import Q4N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ QG Qaa Qac QT QJ QbR Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaA QY Qas QbC QU QbJ QhO Qcg QfG QZ QJ.
Import alignment.
Import Qvv Qfn Qew Qan Qai QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import panLang.
Import Qvv Qbm.
Local Abbreviation scan_loop:=(While outer_guard Ydw).
Import QKU.
Import Qar Qaq Qad.

Import QwS QAk QsV QaR.
 

Import Qyv.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY.
Import list.
Import pan_commonProps.
Import Qb7 Qan.
Import QbW Qar Qaq Qad.
Import Qv9 QaA.
Import QU Qaa QQ QT QJ QY.
Import QaR Qbb Qbm.
Import Qas.
Import Base.
Import words alignment.
Import QT QU QQ Qac QJ Qaq Qad.


Import QbC QaA.
Import QG.
Import Qfn QhO Qas.
Import QsV.
Import QavT.


Import QwS QaR.
Import QqW.
Import QwY Qvv.
Import Qvu QtB QrX.
Import Qyv QK0 Qbb Qbm QbW Qar QY.
Import QaBI QuV Qoc QlT QEJ Q4N Qv9 Qeu.
Import Qr3.
Import QZ.
Import QcJ3 QaPm QOo Qabe QbJ Qrk QaW Qaj.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import Qa5D.
Import QbgF QOK QbO6 Qa64.
Import QcbO.
Import Qa0 Qbuu Qg6 QaW Qaj Q5X QbCM QY.
Definition Ycrk {F}(en returned:state 64 F)bs :=
w2n YF<=w2n bs ->
YcB en bs ->
YcB returned bs.

Theorem Ykji input ctxt s0 k out beacon(sys en t tailfin last returned after:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower livefloor kbuf address target rv child:
let wanted:=scan_words(set_clock k s0)pl bo in
let seed:=YXz en dir buf packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached QG.entry_call start YaW beacon ->Ya beacon(strlit "pl")pl ->
reached YaW beacon sys_body sys ->Yl sys=Yl beacon ->
Ya sys(strlit "target")target ->Y6h sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
system_builder_geometry sys bs tx arr buf floor ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
evaluate(sys_body,sys)=(Some(panSem.Return rv),returned) ->lower<=clock returned ->
reached sys_body sys YeX en ->Ya en(strlit "out")packet ->
evaluate(Ybk,en)=(None,t) ->evaluate(Yon,t)=(Some(panSem.Return rv),last) ->
Yl returned=Yl last ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Tables en ->
YjJ en bs tx buf arr ->YeL en bs arr ->
reached sys_body sys Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
let P:=fun t=>YatG bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)t(w2n packet+96)in
((exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil) \/
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(YoH,ep)=(None,fin) /\Yl tailfin=Yl fin) ->
let bytes:=w2n stop-w2n packet in
96<=bytes ->w2n msg+176<=w2n packet ->
YEc en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
Yj en dir 24=Word(n2w 0) ->
Ybx tailfin msg ->
YbT tailfin tx ->Ywa tailfin bs ->
exists b final hp0 outer sources,
reached Ybk en YbG b /\
evaluate(YbG,b)=(None,final) /\Yl b=Yl en /\
Yia b tx hp0 outer sources /\
((exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil) ->sources=nil) /\
(forall r,List.In r sources ->Yas r=32 ->cache_safe_row tailfin r) /\
((wanted(pl+n2w 48)%w /\
Yawe b bs pl tx msg fence first seed /\
forall(_:exists v,YfM sources v),
Ya9b b bs pl msg sources /\
forall mid,reached YbG b YbX mid ->
let Loop:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\YjJ u bs tx buf arr) /\YbA u msg) /\Ymn b u tx wanted /\Ykj mid u tx in
(forall s X,reached YbX mid(Yh guestFn_idx_start_storage)s ->Done s ->Yl6 s msg ->Loop X s ->Ydc s bs tx buf arr msg owns X ->YUY mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->YmU s tx addr) ->
YTO start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuO s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Loop(Ygy s t X)t ->Ydc t bs tx buf arr msg owns(Ygy s t X) ->
YhU t hp0 sources(Ygy s t X) ->
YUY mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygy s t X)sources)) ->
YbJ0 start sys t bs arr packet /\YOh sys returned rv bs pl rows n bo arr cell /\Ycrk en returned bs /\(forall a,wanted a ->memory t a=memory en a)).
Proof.
intros wanted seed owns Reg Tables D start Out Site Beacon Local First Frame Target Pair Cell Geo Journal
Run Cut Tail Name Inc Mark Last U P Init Cb Rb
After Child Live Ret bytes Len Packet Cat Zero Warm Fields0 Em0.
pose proof(YaC9 sys bo arr pl rows n bs cell Pair)as Prior.
destruct(YfcR input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv en packet
D Out Site U P Cut Run Prior Cell Tail Name)as(Early & _).
destruct(Yb7k input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv D Out Site U P Cut Run Pair Cell)
as(a2 & f2 & c2 & b2 & p2 & A2 & T2 & B2 & O2 & D2 & E2 & K2 & G2).
destruct(Yb7j sys after tailfin en a2 f2 b2 child c2 packet p2
(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Out Site))
After Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom & Byte & Keep & Keys).
 
assert(Rt:YZ tailfin bs tx msg fence first owns).
{ destruct Init as(X & _ & ((TablesE & _) & _) & _).
pose proof TablesE as(_ & _ & _ & _ & _ & _ & _ & BL0 & TL0 & MF0 & _).
refine(YaxA en tailfin bs tx msg fence first owns packet bytes TablesE
(or_intror(conj eq_refl eq_refl))Len ltac:(lia)ltac:(lia)Packet
ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)_ _ _(eq_sym Dom) (eq_sym Byte)
(fun a Outside=>eq_sym(Keep a Outside))).
all: symmetry;apply Keys;cbn;tauto. }
assert(Stable:YbA en msg /\w2n dir<=w2n buf).
{ destruct Init as(X & _ & ((TablesE & Catalog) & Span & _) & _).
split.
- assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:Ybx en msg).
{ refine(YqU tailfin en msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YA in Within;rewrite Yq in Within by lia;lia. }
exact(Yep5 en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns Cat TablesE(proj1 W)(proj2 W)).
- destruct Catalog as(h & parts & records & zones & old & fresh & index & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & ix & Nix & _ & Ready & _) & _).
pose proof(Span h ix H Nix Ready(Yv ix)88(or_introl(conj eq_refl eq_refl)));lia. }
destruct Stable as(Stable & DirBuf).
assert(Here:reached sys_body sys Ybk en).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Run)as FirstTime.
pose proof(YaN _ _ _ _ Here)as Time;rewrite Run,Inc in Time;cbn[snd]in Time.
destruct(YetR input ctxt s0 k beacon sys en lower bs pl rows n bo arr tx log buf cell floor fence first packet stop target
D Beacon Local First Frame ltac:(lia)U P Target Here Prior Geo)as(nib & Ni & PL & BO & BOend & Fields).
assert(KB:FLOOKUP(globals en)Ybz=Some(ValWord buf)).
{ rewrite(YTZ sys en _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Out Site))Here).
exact(system_builder_key _ _ _ _ _ _ Geo). }
destruct Geo as[BufKey Ord Bound Buf Align Bend Floor].
pose proof(proj1 Ord)as O.
pose proof Prior as((BsG & _) & (idx & hp & key & j & bl & tab & _ & _ & _ & _ & _ & _ & _ & Arr & _ & BG & _ & Sp & _) & _).
rewrite BsG in BG;injection BG as <-.
assert(DirLow:floor<=w2n dir).
{ destruct Cat as(hc & pts & rs & zs & os0 & fs0 & ix & Hc & Dir & Blocks & Trans & GroupC & StrongC & Apart & N0 & Width0 & Low0 & Ready0 & Area & Scratch0 & Spec & Floors & _);exact(proj1 Floors). }
assert(Ms:sourceBase<=w2n msg).
{ pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & BL & TL & MF & _).
assert(sourceBase<=w2n YF)by(vm_compute;discriminate);lia. }
pose proof(proj1(proj2(Fields(pl+n2w 48)%w(or_introl eq_refl))))as Low.
rewrite Yq in Low by(pose proof(w2n_lt bs);lia).
assert(Wide:forall a,wanted a ->(104<=w2n a /\w2n a+8<=floor) /\
Yfx owns(N.max(w2n nib+64)(w2n YF))bs arr buf a).
{ intros a[Old|(L & S & Nib)];[exact(Fields a Old)|].
specialize(Nib nib).
rewrite <-(YjS input ctxt s0 k sys Ybk en D
(Yn _ _ _ _ _ _ Out Site)Here)in Nib.
specialize(Nib Ni).
assert(104<=w2n YF)by(vm_compute;discriminate).
unfold Yfx;split;[lia|].
split;[lia|split;[lia|split;[left;lia|split;[left;lia|]]]].
exists(n2w 88:word 64),(w2n bs+80-88);split.
- left;left;left;right;right;right;right;right;split;reflexivity.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Selected:forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/ YgB pl bo a).
{ intros a W;pose proof(proj1(Wide a W));destruct W as[H0|[H0 _]];[right;exact H0|left;lia]. }
destruct(YgHx input ctxt s0 k out sys en t tailfin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address wanted
D(Yad _ _ _ D)Out(Yn _ _ _ _ _ _ Site Here)ltac:(lia)DirBuf Ord ltac:(lia)PL BO BOend
(fun a W=>proj1(Wide a W))Selected Ms Init KB Ni ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(lia)Bend Align Stable(fun a W=>proj2(Wide a W))U P ltac:(lia)Cb Rb Arr Buf Floor
(Yn _ _ _ _ _ _ Out Site)Here BufKey O ltac:(lia)Ret Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Inc)
as(b & final & hp0 & outer & sources & Build & BRun & Fr & Dir & Nil & SafeRows & End).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Fr|split;[exact Dir|split;[exact Nil|split;[exact SafeRows|]]]]]].
intros Sites;destruct(End Sites)as(CacheMark & Index & Rows & Output & _ & _ & Post).
destruct(Post(fun _ W=>or_introl W))as(Catalog & Words).
split;[exact CacheMark|split].
{ exists en,t,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
refine(conj Tail(conj Name(conj Inc(conj Mark(conj Last(conj _(conj Journal(conj Early(conj Packet(conj _(conj Rows(conj Output(conj(fun a H=>Words a(or_introl H))Catalog))))))))))))).
- constructor;assumption.
- unfold bytes in Len;lia. }
split;[|exact Words].
intros Sponge Next.
assert(Visit:reached sys_body sys Yon t)by(eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya t(strlit "out")packet)by(unfold Ya;rewrite(Yhv _ _ _ _ Inc);exact Name).
pose proof(YaN _ _ _ _ Visit)as VisitTime;rewrite Run,Mark in VisitTime;cbn[snd]in VisitTime.
assert(EntryMap:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
apply(YmT last returned bs Last).
exact(YdFI start t last lower rv bs tx packet stop msg fence first _ Sponge EntryMap(Yad _ _ _ D)U P
(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Visit))OutM Mark ltac:(lia) (proj1 Catalog)Packet
ltac:(unfold bytes in Len;lia) (or_intror(conj eq_refl eq_refl))(Index Next)).
Qed.
End QcbP.

Module QcKq.
Import Qbb7 QaMV Qa5r Qan.
Import Q5q Qlj Qdj Qcs Qvv.
Import QbpN QfR.
Import Qbuh Qn8 Quz QZ Qi4.
Import QbnA Q6F Q4N.
Import QapK QU.
Import QE4 QRO QlT.
Import Qga.
Import Q8w.
Import Qk7.
Import QbQ.
Import QaCh.
Import QbGD QatP.
Import Qr2 Qbur.
Import QaJM QCo QB8 Qah Qew QbM.
Import Q9R.
Import QcKl.
Import QauF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbC QcP Qas QeG Qcl Qai QbR QbJ Qft QY QaQ QU QaE Qac QN QT QJ QG.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qava.
Import QbzW QaQ Qcl.
Import QaaO Q7u.
Import Qbur QuV Qa1 QaK Qoc Qh8 Qa1R.
Import QN.
Import QaDs Qft.
Import Qb2.
Import Qbz4.
Import QsV.
Import Q4N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QG Qac QT QJ QbR.
Open Scope N_scope.
Import QaA QY Qas QbC QU QbJ QhO Qcg QfG QJ.
Import alignment.
Import Qvv Qfn Qai.
Import panLang.
Import Qvv.
Import QKU.
Import Qad.

Import QwS QAk QsV QaR.
 

Import Qyv.
Import Qvu.
Import Qrk Qai.
Import QwY.
Import list.
Import pan_commonProps.

Import Qad.
Import Qv9 QaA.
Import QU QT QJ QY.
Import QaR.
Import Qas.
Import Base.
Import words alignment.
Import QT QU Qac QJ Qad.


Import QbC QaA.
Import QG.
Import Qfn QhO Qas.
Import QsV.
Import QavT.


Import QwS QaR.
Import QqW.
Import QwY Qvv.
Import Qvu QtB QrX.
Import Qyv QY.
Import QaBI QuV Qoc QlT Q4N Qv9 Qeu.
Import Qr3.
Import QOo Qabe QbJ Qrk.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).


Import QaB QcbI QcbJ.
 
Import QaCi QbPi Qaf QUZ Qdm QbW0 QafC Qb7 Qan QG Qaa Qab.
Import Qaj Qb2R QcO Quf Qbf8 QaW.
Import QbnH Qau QacD Qb4f QbKr QbKs QtA QaT QaO QZ Qaq.
Import QcbK QB8 QbJB.
Import Qckx.
Import QbgF QOK QbO6 Qa64.
Import Qar QcbP Qoc QQ Qac.
Theorem YgHu input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW beacon ->
Ya beacon(strlit "pl")pl ->Yyx Yk9 beacon sys ->
reached QG.entry_call start sys_body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->
YbO beacon bo arr pl rows n bs cell ->w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->
exists after tailfin child msg before mark last packet tx log buf dir floor fence first target stop address,
YLk after tx log address /\fresh_keep_h sys after tx /\
Ya after(strlit "msg")msg /\Ybx after msg /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached sys_body sys Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached sys_body sys YeX before /\Ya before(strlit "out")packet /\
evaluate(Ybk,before)=(None,mark) /\evaluate(Yon,mark)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\
Ya sys(strlit "target")target /\system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let wanted:=scan_words start pl bo in
let FrameOK:=Y9c dir buf sys before \/Yd04 start sys lower dir buf in
let Shared:=(FrameOK \/Y9c dir buf sys tailfin) /\YeL tailfin bs arr /\Ywa tailfin bs in
let Common:=Shared /\Ybx tailfin msg in
let Inv:=YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in
let Goal:=QcbO.YbJ0 start sys mark bs arr packet /\YOh sys fin rv bs pl rows n bo arr cell /\Ycrk before fin bs /\(forall a,wanted a ->memory mark a=memory before a)in
(exists launch launched head endrun ret,
reached Yax after Ycq launch /\
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) /\
YjC launch child /\YD launch child /\YaR launch bs tx msg fence first owns /\
reached Ycq launch driver head /\evaluate(driver,head)=(Some(panSem.Return ret),endrun) /\
Yl tailfin=Yl endrun /\YFl head tx log address /\
YaR head bs tx msg fence first owns /\Inv head /\(Yce head /\(forall ev,YD head ev ->Yab head ev) /\Y15 head /\((forall ev,YD head ev ->Ydp head ev) /\YHx head) /\(forall ev,YD head ev ->Yj head ev 112=panSem.Word msg)) /\Yq4 msg tx head /\Ycpu head tx /\lower<=clock endrun /\
(forall parent,packet_live head head parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)) /\
let Live:=YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
((forall x y,reached driver head Ybv x ->Ya x(strlit "done")(n2w 1) ->
evaluate(Ybv,x)=(None,y) ->lower<=clock y ->YbGS head x y ->~YaEe x ->Inv x ->Yce x ->
driver_orders bs pl bo msg tx head x ->Live x ->((Inv y /\driver_orders bs pl bo msg tx head y) /\YbCN bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)y) /\(Ya y(strlit "go")(n2w 0) \/Yce y /\Live y)) ->
(forall x y(op:word 8),reached driver head Yz x ->
eval x Yan=Some(ValWord(w2w op)) ->~Yer x op ->evaluate(Yz,x)=(None,y) ->
lower<=clock y ->Inv x ->Yce x ->driver_orders bs pl bo msg tx head x ->Live x ->(Inv y /\driver_orders bs pl bo msg tx head y) /\Yce y /\(~Yato x ->Live y)) ->
Inv tailfin /\Inv before /\Yq4 msg tx tailfin /\YaYl sys lower pl bo /\
(forall a,YaGP head bs pl bo a ->memory endrun a=memory head a) /\

YbCN bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)tailfin) /\
((exists ep fin0,mapped ep /\YatG bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)ep(w2n packet+96) /\evaluate(YoH,ep)=(None,fin0) /\Yl tailfin=Yl fin0) ->
Inv tailfin ->Inv before ->Common ->
YbT tailfin tx ->
exists b final hp0 outer sources,
reached Ybk before YbG b /\
evaluate(YbG,b)=(None,final) /\Yl b=Yl before /\
Yia b tx hp0 outer sources /\
((exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil) ->sources=nil) /\
(forall r,List.In r sources ->Yas r=32 ->cache_safe_row tailfin r) /\
((wanted(pl+n2w 48)%w /\
Yawe b bs pl tx msg fence first(YXz before dir buf packet) /\
forall(_:exists v,YfM sources v),
Ya9b b bs pl msg sources /\
forall mid,reached YbG b YbX mid ->
let Loop:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\YjJ u bs tx buf arr) /\YbA u msg) /\Ymn b u tx wanted /\Ykj mid u tx in
(forall s X,reached YbX mid(Yh guestFn_idx_start_storage)s ->Done s ->Yl6 s msg ->Loop X s ->Ydc s bs tx buf arr msg owns X ->YUY mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->YmU s tx addr) ->
YTO start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuO s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Loop(Ygy s t X)t ->Ydc t bs tx buf arr msg owns(Ygy s t X) ->
YhU t hp0 sources(Ygy s t X) ->
YUY mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygy s t X)sources)) ->
Goal))).
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell.
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Ycgf input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)
as(First & Frame & Pair).
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Y4l sys fin rv(YN _ _ C0 _ _ Root)Run)as(ptr & Operand).
destruct(Yfc0 input ctxt s0 k sys lower ptr D Root Operand Cut U P)
as(out & si & pl' & bs' & hp & _ & _ & Out & Site & _).
destruct(YfYP input ctxt s0 k out beacon sys fin lower bs pl rows n bo arr cell rv
D Beacon First Frame Out Site U P Time Run Pair Cell)
as(after & tailfin & child & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & address &
AF & TA & MsgA & WarmA & Journal & At & Child & Tail & Name & Both & End & Clock & Target & Geo & Packet & Span96 & Publish & TxKeep & Branch).
assert(Len:96<=w2n stop-w2n packet)by lia.
rewrite system_incorporate_shape in Both.
destruct(YaB Ybk Yon _ _ _ eq_refl Both)as(mark & Inc & Mark).
exists after,tailfin,child,msg,before,mark,last,packet,tx,log,buf,dir,floor,fence,first,target,stop,address.
split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|].
split;[exact Journal|split;[exact At|split;[exact Child|]]].
split;[exact Tail|split;[exact Name|split;[exact Inc|split;[exact Mark|]]]].
split;[exact End|split;[exact Clock|split;[exact Target|split;[exact Geo|]]]].
split;[exact Packet|split;[exact Span96|]].
intros owns wanted FrameOK Shared Common Inv Goal.
destruct(Yb7k input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Pair Cell)
as(a2 & f2 & c2 & b2 & p2 & A2 & T2 & B2 & O2 & D2 & E2 & K2 & G2).
destruct(Yb7j sys after tailfin before a2 f2 b2 child c2 packet p2(YN _ _ C0 _ _ Root)
At Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom & Byte & Keep & Keys).
assert(Build:Inv before ->FrameOK ->
Yj before dir 24=Word(n2w 0) /\YatM(fun _ _=>False)buf dir buf before /\YAj before).
{ intros(_ & (hpB & parts & recs & zones & os & fs & ix & _ & (_ & Acc & _) & _) & _)Ok.
exact(Yfuk input ctxt s0 k beacon sys before fin rv lower dir buf
D Beacon Entry Root U P Time Run Tail(system_builder_key _ _ _ _ _ _ Geo)Acc Ok). }
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(InitScan:Inv before ->YbT tailfin tx ->Ybx tailfin msg ->
Yj before dir 24=Word(n2w 0) ->YatM(fun _ _=>False)buf dir buf before ->YAj before ->
let X:=YXz before dir buf packet in
YOd before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
Ydc before bs tx buf arr msg owns X).
{ intros Published Fields Warm Zero Slab Pairs.
pose proof(proj1 Published)as(_ & _ & _ & _ & _ & _ & _ & _ & TF & _).
assert(Bs:88<=w2n bs)by(pose proof Prior as((_ & PlLow & Lo & _) & _);lia).
apply(Yc1g sys before bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns
Published Pairs Geo Bs(or_intror(conj eq_refl eq_refl))Len Packet);[| |exact Zero|exact Slab].
- apply(Yhg tailfin before tx Fields).
intros spec I;pose proof(YBv spec I).
unfold Yj;apply TxKeep;unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
- pose proof(w2n_lt stop).
refine(YqU tailfin before msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YA in Within;rewrite Yq in Within by lia;lia. }
destruct Branch as(launch & launched & head & endrun & ret & Visit & Launch & Quiet & Active & Group & Head & Drive & E & Seed & Joint & Placed & Orders & Marks & _).
pose proof(Yfug head bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Joint)as Initial.
exists launch,launched,head,endrun,ret.
split;[exact Visit|split;[exact Launch|split;[exact Quiet|split;[exact Active|split;[exact Group|]]]]].
split;[exact Head|split;[exact Drive|split;[exact E|split;[exact Seed|split;[exact(proj1 Joint)|split;[exact Initial|]]]]]].
assert(EndTime:lower<=clock endrun).
{ pose proof(YaN _ _ _ _ At)as T;rewrite Run,Child in T;cbn[snd]in T.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Visit Head))as R.
rewrite Child,Drive in R;cbn[snd]in R;lia. }
split;[exact Placed|split;[exact Orders|split;[exact Marks|split;[exact EndTime|]]]].
assert(Low:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YF)with 2701132496 in Sp;lia).
pose proof(YftZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head owns
(proj1 Joint)(fun _ _ W=>or_introl W)Low Seed)as Packets.
split;[exact Packets|].
intros Live;split.
{ intros Done Step.
assert(B80:w2n bs+80<=w2n log)by exact(Ydb0 input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log
D Out Site Cut U P Pair Geo Journal).
pose proof Seed as(_ & Addr & AfterLog & _).
assert(LS:Live head).
{ destruct(Packets child)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Head))as Seen.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YgDg head endrun ret lower bs pl rows n bo arr tx log buf cell dir floor
msg fence first owns address(w2n packet+96) (driver_orders bs pl bo msg tx head)Low B80 AfterLog Addr LS(fun _ _ W=>or_introl W)
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Seen))Initial(conj Orders(fun _ _=>eq_refl)) (proj1 Placed)
(YclB bs pl bo msg tx head)
(fun x y hp _ _ H Keep G=>YbX8 head x y bs pl rows n bo arr tx log buf msg fence first packet stop hp H Keep(proj1 G))
Done Step Drive EndTime)as((EndInv & EndOrders & Early) & Returned).
pose proof(YaFA endrun tailfin bs pl rows n bo arr tx log buf cell dir msg fence first floor owns E EndInv)as Final.
assert(Cs:code sys=Yi)by exact(YN _ _ C0 _ _ Root).
assert(Kt:keeps_key(Yae true)YgW Yax=true)by(vm_compute;reflexivity).
assert(St:FLOOKUP(globals before)(Yae true)=FLOOKUP(globals tailfin)(Yae true)).
{ rewrite(proj1(Ya0J sys before _ Cs Tail)).
rewrite(Yao _ _(proj1 system_keeps_builder_globals)(Yax,after)(YN _ _ Cs _ _ At)Kt _ _ Child).
symmetry;exact(proj1(Ya0J sys after _ Cs At)). }
assert(Mt:mapped tailfin)by exact(YP _ _ _ _ Child(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)).
pose proof(Yft3 tailfin before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
Mt Final Packet(or_intror(conj eq_refl eq_refl))Len Dom Byte Keep Keys St)as Published.
split;[exact Final|split;[exact Published|split;[exact(Y56 msg tx endrun tailfin(f_equal(@memory _ _)E)EndOrders)|]]].
split;[|split;[exact Early|];exact(Yecn bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)endrun tailfin E Returned)].
exact(YftJ input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell rv head endrun ret
D Beacon First Frame Out Site U P Time Run(YaC9 sys bo arr pl rows n bs cell Pair)Cell Seen Drive(fun a W=>Early a(or_introl W))). }
intros Result Final Pub((SlabCase & Rows & Em) & Warm)Fields.
pose proof(Yft2 tailfin before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(proj1 Final)(proj1(proj2 Final))Packet(or_intror(conj eq_refl eq_refl))Dom Byte
ltac:(intros h H a _ Ap;apply Keep;intros i I E0;subst a;pose proof(w2n_lt stop);rewrite Yq in Ap by lia;lia)Rows)as Rb.
assert(Ok:FrameOK).
{ destruct SlabCase as[Ok|Old];[exact Ok|left].
pose proof(proj1 Final)as(_ & _ & _ & _ & _ & _ & _ & _ & TxEnd & Fence & _).
pose proof(w2n_lt stop);pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
intros a Lo Hi;rewrite Keep;[exact(Old a Lo Hi)|].
intros i I E0;subst a;rewrite Yq in Hi by lia;lia. }
destruct(Build Pub Ok)as(Zero & Slab & Pairs).
pose proof(InitScan Pub Fields Warm Zero Slab Pairs)as Scan.
destruct Pub as(_ & Cat & (Cb & _)).
exact(Ykji input ctxt s0 k out beacon sys before mark tailfin last fin after
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower first(n2w 0)address target rv child
D Out Site Beacon Local First Frame Target Pair Cell Geo Journal Run Time Tail Name Inc Mark End U P
(ex_intro _ _(conj(fun _ _ I=>I)Scan))Cb Rb At Child(or_intror(or_intror Result))Len Packet Cat Zero Warm Fields Em).
Qed.
End QcKq.

Module QbDA.
Import QdF.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QaB Qn8 Quz Qvd Q3n QaHV Qew QT Q6F QU Qs5 QaM QQ QKs Qab QJ Qac Qe4 QN QaX Qaq QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation get_body:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import QaP2 ProtectedGlobal.
Section Completed.
Context {F:Type}(en:state 64 F)(addr buf:word 64).
Hypothesis M:mapped en.
Hypothesis Fit:w2n buf+64<=dimword 64.
Local Definition complete p:=forall s t rv,reached index_body en p s ->
Ya s(strlit "addr")addr ->Ya s(strlit "kb")buf ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->(globals t=globals s /\Ychm buf s t) \/Ydz1 en buf t rv.

Local Lemma complete_key p q:YAK p ->falls_through p=true ->complete q ->complete(Seq p q).
Proof.
intros Piece Fall Next s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaB _ _ _ _ _ Fall Run)as(u & Put & Tail).
destruct(YKu s u buf p Piece(proj1 Ms)K Fit Put)as(Loc & Around).
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))
ltac:(unfold Ya;rewrite Loc;exact A)ltac:(unfold Ya;rewrite Loc;exact K)Tail)as[(Global & D & B & Keep)|Done];[left|now right].
destruct(evaluate_invariants _ _ _ _ Put)as(Dom & _ & Byte & _).
split.
- rewrite Global;apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ s u _(proj1 Ms)Put).
destruct Piece as[->|[->| ->]];reflexivity.
- split;[now rewrite D|split;[now rewrite B|intros a J;rewrite(Keep a J);exact(Around a J)]].
Qed.

Local Lemma complete_lookup retshape args g e:
complete(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yq2 true))).
Proof.
intros s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(YAJ(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:Yl pre=Yl s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(Yb03 _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit & Body)].
- left;pose proof(eq_trans Exit(eq_trans Hit Fr))as E.
split;[exact(f_equal(@globals 64 F)E)|].
exact(conj(f_equal(@memaddrs 64 F)E)(conj(f_equal(@be 64 F)E)(fun z _=>f_equal(fun a=>memory a z)E))).
- right.
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
destruct(Yamc true index_body en pre last addr buf rv(proj1 M)Visit
ltac:(unfold Ya;rewrite Loc by discriminate;exact A)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Body)
as(g0 & mid0 & u & z & val0 & _ & _ & _ & _ & AtU & _ & KB & Alloc & Ez & Cz & _).
exists u,z;exact(conj AtU(conj KB(conj Alloc(conj(eq_trans Exit Ez)(eq_trans Cl Cz))))).
Qed.

Theorem YcAq t rv:
Ya en(strlit "addr")addr ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
(globals t=globals en /\Ychm buf en t) \/Ydz1 en buf t rv.
Proof.
intros Addr Key Run.
pose proof(reached_root index_body en)as At.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(x & last & Read & _ & Visit & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final).
rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
change(FLOOKUP(globals en)Ybz=Some x)in Read;rewrite Key in Read;injection Read as <-.
assert(Ex:Yl t=Yl last)by(rewrite Final;reflexivity).
assert(Cl:clock t=clock last)by(rewrite Final;reflexivity).
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:complete q);
[|destruct(P st last rv Visit ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr])
ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity])Tail)as[(Global & D & B & Keep)|(u & z & Au & Ku & Ev & Ez & Cz)]]end.
- repeat first[solve[apply complete_lookup]|apply complete_key;[unfold YAK;auto 6|reflexivity|]].
- left;rewrite Final;exact(conj Global(conj D(conj B Keep))).
- right;exists u,z;exact(conj Au(conj Ku(conj Ev(conj(eq_trans Ex Ez)(eq_trans Cl Cz))))).
Qed.
End Completed.
End QbDA.

Module QcbQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc4 QmA Qd2 QiI QzI QgC Qaq QQ Qad QdJ.
Open Scope N_scope.

 
Lemma Yki3 {F}(s t:state 64 F)h top dir parts records zones
(old next:word 64->N->Prop):
YcF s h dir parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->
Yo t top ->w2n h<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b len,Yea s h dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a) ->
(forall p k,old p k ->Ycr parts records zones p k) ->
(forall p k,next p k ->old p k \/ (w2n h<=w2n p /\24<=k /\w2n p+k<=w2n top)) ->
exists more,YoA h parts records zones more records zones /\
YcF t top dir more records zones /\
forall p k,next p k ->Ycr more records zones p k.
Proof.
intros Cat M D B Pt Grow Name Keep Prev Origin.
destruct(N.le_gt_cases(w2n h+24)(w2n top))as[Large|Small].
- exists(YoK parts h top);split.
+ split;[intros b l P;now left|split;[intros ad R;now left|intros b l R;now left]].
+ split;[exact(YoN s t h top dir parts _ records zones Cat M D B Pt Grow
(or_intror(conj eq_refl Large))Name Keep)|].
intros p k J;destruct(Origin p k J)as[Old|(Low & Wide & End)].
* destruct(Prev p k Old)as((b & l & P & A) & Rest).
split;[exists b,l;split;[now left|exact A]|exact Rest].
* destruct Cat as(_ & _ & _ & Fit & _ & Lists).
destruct Lists as[_ Rows _ _ _ Limit].
split;[exists h,(w2n top-w2n h);split;[right;auto|lia]|split].
-- intros ad R;destruct(Rows ad R)as(b & l & S & U & V).
pose proof(Fit b l S);left;lia.
-- intros ad j b l R Z;pose proof(Limit ad j b l R Z);left;lia.
- exists parts;split;[apply Y0Z|split].
+ exact(YoN s t h top dir parts _ records zones Cat M D B Pt Grow
(or_introl eq_refl)Name Keep).
+ intros p k J;destruct(Origin p k J)as[Old|(Low & Wide & End)];[exact(Prev p k Old)|lia].
Qed.
End QcbQ.

Module QcbR.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QbW QaO Qe0.

Import QDZ Qaq Qi4.
Lemma YkJT {F}(s t:state 64 F)bs tx msg fence first hp stop(owns X:word 64->N->Prop)
(oldParts next:word 64->N->Prop):
YZ s bs tx msg fence first(fun b n=>owns b n \/oldParts b n) ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->Yje s bs tx msg owns X ->Yb0 X s t ->
(forall p k,next p k ->oldParts p k \/ (88<=w2n p /\24<=k /\w2n hp<=w2n p /\w2n p+k<=w2n stop)) ->
YZ t bs tx msg fence first(fun b n=>owns b n \/next b n).
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
intros Stop Al Span BG TG Dom Byte Cover Kept Origin.
assert(Small:YcS s hp owns((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Rd & Gap).
split;[exact Rd|intros u k b n J;exact(Gap u k b n(or_introl J))]. }
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp old fresh warm Ptr Block Tx Warm Small a C)as(p & l & J & W);exact(Kept p l a J W). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|]].
-- pose proof(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byte
(fun r b len a I Seg W=>Keep a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ b(ex_intro _ len(conj I(conj Seg W))))))))))as After.
split;[|exact(proj2 After)];intros r I;destruct(proj1 After r I)as(Rd & Gap).
split;[exact Rd|intros p k q l[J|J]S].
++ exact(Gap p k q l(or_introl J)S).
++ destruct(Origin p k J)as[Prev|(_ & _ & Low & _)].
** exact(Gap p k q l(or_intror Prev)S).
** destruct(proj1(proj1 Gr r I))as(Base & _ & Wide & Live).
pose proof(Ycu s hp _ _ _ _ Live Base Wide q l S).
right;lia.
-- intros b len[J|J].
++ pose proof(Bounds b len(or_introl J));lia.
++ destruct(Origin b len J)as[Old|New];[pose proof(Bounds b len(or_intror Old))|];lia.
Qed.
End QcbR.

Module Qba8.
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

Definition Ya8s {F}(s:state 64 F)dir(X Y:word 64->N->Prop)h parts records zones:=
(forall b n,Yea s h dir parts records zones b n ->X b n) /\
(forall p k,Y p k ->Ycr parts records zones p k) /\
forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s h ix ->Yat Y ix.

Lemma Ya8t {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64)h top(X old next:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u(Y:word 64->N->Prop)extra=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet
(w2n stop-w2n packet)msg fence first(fun b k=>owns b k \/Y b k)extra in
mapped s ->Reg s old(Ya8s s dir X old) ->
Yo s h ->Yo t top ->aligned 3 top ->w2n h<=w2n top<=w2n Yy ->
Yje s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s h ix ->forall b n,YV ix b n ->X b n) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->Yb0 X s t ->
(forall p k,next p k ->old p k \/ (88<=w2n p /\24<=k /\w2n h<=w2n p /\w2n p+k<=w2n top)) ->
Reg t next(fun hp ps rs zs=>(forall p k,next p k ->Ycr ps rs zs p k) /\
forall ix,FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv ix)) ->Yay t hp ix ->Yat next ix).
Proof.
intros owns Reg M(Rt & Catalog)H P Al Span Cover Ic Names D B Keep Origin.
split.
- exact(YkJT s t bs tx msg fence first h top owns X old next Rt H P Al Span
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))D B Cover Keep Origin).
- assert(Pre:YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(Ya8s s dir X old)).
{ split;[exact(Yd8 s bs tx msg fence first _ _ Rt(fun _ _ J=>or_introl J))|exact Catalog]. }
destruct Catalog as(hp & a & r & z & os & fs & index & Ptr & _ & _ & _ & _ & _ & _ & Name & _ & _ & Rd & _).
assert(hp=h)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
refine(proj2(Yb8F s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first h top X _
(fun hp ps rs zs=>(forall p k,next p k ->Ycr ps rs zs p k) /\
forall ix,FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv ix)) ->Yay t hp ix ->Yat next ix)
M Pre H P Al Span Cover _ Ic Names D B Keep)).
intros parts records zones o f(Read & Prot & Gap)Dir _ _ _ _.
destruct(Yki3 s t h top dir parts records zones old next Dir M D B P(proj1 Span)
(Names _(or_intror(or_intror(or_introl eq_refl)))) (fun p l J a=>Keep p l a(Read p l J))Prot
ltac:(intros p k J;destruct(Origin p k J)as[O|N0];[now left|right;lia]))as(more & Growth & Cat & Safe).
exists more,records,zones;split;[exact Growth|split;[exact Cat|split;[exact Safe|]]].
intros ix N0 R.
rewrite Names,Name in N0 by(cbn;tauto);injection N0 as Eq.
assert(After:Yay t top index).
{ pose proof Rd as(Base & W & Wide & Live).
refine(conj Base(conj W(conj Wide _))).
refine(Yfr s t h top _ _ _(table_lanes index)_ Live(proj1 Span)W eq_refl D B _).
intros b len x J;exact(Keep b len x(Ic index Name Rd b len J)). }
assert(index=ix)by(exact(Ya6 t top top index ix(YaO t top index After)(YaO t top ix R)Eq)).
subst ix;intros p k q l J S;destruct(Origin p k J)as[Old|(_ & _ & Low & _)].
+ exact(Gap index Name Rd p k q l Old S).
+ right;exact(N.le_trans _ _ _(Yb71 s h index Rd q l S)Low).
Qed.
End Qba8.

Module QbHd.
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
Theorem YkJ8 {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
Yalf s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Y6s msg st item in
YahG s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(fun X=>YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(Ya8s s dir X Y) /\YCY s h buf X /\Yat X item /\Yat(YV st)item).
Proof.
intros L PL B O A K F0 H(Named & Size & Live & Loc & Gap & Order & Runtime & hp & parts & records & zones & old & fresh & index &
Ptr & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Shield & Clear) & Last).
assert(hp=h)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
intros owns Y.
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
intros b len p k[C|(-> & ->)]Seg;[exact(Disjoint b len p k C(or_introl Seg))|exact(proj2(proj2(proj2(Order p k(or_introl Seg))))) ].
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
+ exact(Disjoint b len p k C(or_intror(conj Seg High))).
Qed.

Lemma YgTK {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Y6s msg st item in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
Yalf s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
exists X,YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(Ya8s s dir X Y) /\
YCY s h buf X /\Yat X item /\
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\w2n pl<=w2n b /\YS b len buf 64) /\
Yje s bs tx msg owns X /\
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s h ix ->forall b n,YV ix b n ->X b n).
Proof.
intros owns Y L PL B O A K F0 H R.
destruct(Ycao s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K F0 H
(YkJ8 s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H R))
as(X & (Reg & Live & Gap & _) & Bounds & Cover & _ & Ic & _).
exists X;exact(conj Reg(conj Live(conj Gap(conj Bounds(conj Cover Ic))))).
Qed.
End QbHd.

Module QbDB.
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

Theorem YkJ6 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st:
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
YgI s ws bs pl msg X item ->
Yalf s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
Yalf t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next /\
YbR t top ws next /\YgI t ws bs pl msg(Ygy s t X)next.
Proof.
intros Decl start Sys At U Pair H Al Low Limit Nib NB SB PL B O A K F0 Bs Work Ready Data Res Run Time.
assert(L:88<=w2n pl)by(change(w2n YF)with 2701132496 in SB;lia).
destruct(YgTK s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H Res)
as(Y & Reg & _ & Away & Bounds & Cover & Ic).
destruct Res as(Named & Size & Live & Loc & Gap & Order & _).
pose proof(proj1 Reg)as(h & _ & _ & _ & Ptr & _ & _ & _ & Tx & FM & MF & FH & _).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(Yv1 s ws bs pl msg X(Ydz msg item)item Data(fun p l J _=>J))as Exact.
destruct(YdVk input ctxt s0 k sys s t bs pl msg hp nib lower ret ws item _ st Decl Sys At U Pair H Al Low Limit
Nib ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live hp H)
ltac:(intros p l J;pose proof(proj1(Order p l(or_introl J)));lia)
Work Ready Exact Gap Run Time)as(top & next & P & Al' & Span & Name' & Live' & Gap' & WC & DM).
exists top,next;split;[exact P|split;[exact Al'|split;[exact Span|split]]].
2:{ split;[exact WC|].
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & InX).
refine(Yv1 t ws bs pl msg _ _ next DM _).
intros p l _[J|J];[left;exact(InX p l J)|now right]. }
destruct DM as(_ & _ & _ & _ & _ & _ & Loc' & Origin).
split;[exact Name'|split;[exact Size|split]].
- intros x Pt;unfold Yo in Pt,P;rewrite P in Pt;injection Pt as <-;exact Live'.
- split;[exact Loc'|split;[exact Gap'|split]].
+ intros p l[J|J];[exact(Order p l(or_introl J))|].
destruct(Origin p l J)as[Old|(_ & _ & From & _)].
* exact(Order p l(or_intror Old)).
* pose proof(From hp H);unfold YS;lia.
+ assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(Ya8t s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top Y
(Y6s msg st item)(Y6s msg st next)Ms Reg H P Al' Span Cover Ic _ D Byte _ _).
* intros key In;pose proof ProofBatch0104.QbjU.storage_witness_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|cbn in In|-*;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(Yao _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
* pose proof(YFb input ctxt s0 k sys s hp ws item lower Y Decl Sys At U Pair H Limit Work Ready Away ltac:(rewrite Run;exact Time))as Sites.
intros p l a J C;pose proof C as(Q & E);destruct(Bounds p l J)as(F & W & End & Front & _).
apply(YatZ input ctxt s0 k sys s t ret nib hp a lower Y Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists p,l;auto|exact Sites|exact Run|exact Time].
* intros p l[J|J];[left;now left|].
destruct(Origin p l J)as[Old|(Q & W & From & To)];[left;now right|].
right;exact(conj Q(conj W(conj(From hp H)(To top P)))).
Qed.
End QbDB.

Module QbDC.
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

Theorem YgTL {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64)h ws st item ret:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yhh true)s ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
sourceBase<=w2n h ->aligned 3 buf ->Ya s(strlit "kb")buf ->
Yalf s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
YbR s h ws item ->
evaluate(Yhh true,s)=(Some(panSem.Return ret),t) ->
exists next,Yalf t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop next item.
Proof.
intros M Base Root L PL B O A K F0 H Low Align KB Res Cache Run.
destruct(YgTK s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H Res)
as(X & Reg & (ix & Name & Width & R & Gap) & _ & Bounds & Cover & Ic).
destruct Res as(Nst & Size & Live & Loc & Apart & Order & _).
assert(ix=st)by(apply(Ya6 s h h ix st(YaO s h ix R)(YaO s h st(Live h H)));rewrite Name in Nst;now injection Nst).
subst ix.
pose proof(proj1 Reg)as(hp & _ & _ & _ & H0 & Al & Max & _ & Tx & FM & MF & FH & _).
assert(hp=h)by(unfold Yo in H0,H;rewrite H in H0;now injection H0);subst hp.
assert(Entry:Yast st h buf X s).
{ exists h,st;exact(conj H(conj Al(conj(conj(N.le_refl _)Max)(conj Name(conj Width(conj R(conj Gap(conj eq_refl(or_introl eq_refl))))))))). }
destruct(YcvI initial(Yhh true)s h buf X M Base Root
ltac:(intros p k J;pose proof(Bounds p k J);lia) (fun p k J=>proj2(proj2(proj2(proj2(Bounds p k J)))))
ltac:(lia)ltac:(lia)Align Low st s t ret(reached_root _ _)KB Entry Run)
as((top & next & Ptr & Atop & Span & Named & SizeN & Ready & _ & Addr & Orig) & Kept).
assert(Origin:forall p k,YV next p k ->YV st p k \/
(88<=w2n p /\24<=k /\w2n h<=w2n p /\w2n p+k<=w2n top)).
{ intros p k Seg.
destruct(YaYH s t h top(YV st)st next H Ptr Ready Addr Orig
(fun _ _ S=>S)p k Seg)as[J|(J & Wide & From & To)].
- now left.
- right;exact(conj J(conj Wide(conj(From h H)(To top Ptr)))). }
exists next;split;[exact Named|split;[exact SizeN|split]].
- intros x P;unfold Yo in P,Ptr;rewrite Ptr in P;injection P as <-;exact Ready.
- split;[exact Loc|split].
+ intros p k q l Seg S;destruct(Origin p k Seg)as[J|(_ & _ & Fresh & _)].
* exact(Apart p k q l J S).
* destruct Cache as(_ & _ & _ & _ & Rd);right;exact(N.le_trans _ _ _(Yb71 s h item Rd q l S)Fresh).
+ split.
* intros p k[Seg|J];[|exact(Order p k(or_intror J))].
destruct(Origin p k Seg)as[J|(_ & _ & Fresh & _)].
-- exact(Order p k(or_introl J)).
-- unfold YS;lia.
* destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(Ya8t s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h top X
(Y6s msg st item)(Y6s msg next item)Ms Reg H Ptr Atop Span Cover Ic _ D Byte Kept _).
-- intros key In;pose proof QaBD.storage_allocation_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(Yao _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
-- intros p k[Seg|J];[|left;now right].
destruct(Origin p k Seg)as[S|S];[left;now left|now right].
Qed.
End QbDC.

Module QbDD.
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
Theorem Yk2o input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t:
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
Yalf en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
YgI en ws bs pl msg X item ->Yo en hp ->YbR en hp ws item ->
w2n ws+40<=w2n bs ->Yba start ws ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
forall Y q,YgI t ws bs pl msg Y q ->
exists st',Yalf t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' q.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K F0 Align KB Key ArgIx R Data Ptr Cache End Work Run Y q Q.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yad _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YF)with 2701132496 in Front;lia).
assert(BM:w2n buf+64<=w2n msg).
{ destruct R as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _) & _);lia. }
destruct(YcAq en addr buf Me ltac:(pose proof(w2n_lt msg);lia)t rv Key KB Run)
as[(Gl & Scratch)|(u & last & Hit & LocalK & Ev & E & Cl)].
- pose proof(Yg1A en t ws bs pl msg X item buf L ltac:(lia)BM Data Scratch)as AtT.
pose proof(YdVe t ws bs pl msg _ _ item q AtT Q)as Eq;subst q.
destruct Scratch as(Dom & Byte & Keep).
exists st;exact(Yc8c en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
Me R ltac:(lia)K Gl Dom Byte Keep).
- pose proof(YNv t last ws bs pl msg Y q L(eq_sym E)Q)as LastData.
pose proof(Yn _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yo z h ->scan_words en z bs msg item ->
YgI z ws bs pl msg X item /\YbR z h ws item).
{ intros p z h Site H Words.
refine(YaZR en z ws bs pl msg X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yam _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(YdSb en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx R Hit)
as[(R1 & Words)|(before & mid & val & Seen & (R1 & Words) & Mark & Exit)];
pose proof R1 as(Named & Size & Live & Loc & Gap & Order & (h & os & fs & ws0 & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & Bs & _) & _);
assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YF)with 2701132496 in Front;lia);
assert(Floor:forall b len,YV st b len ->w2n bs<=w2n b /\YS buf 64 b len)
by(intros b len J;destruct(Order b len(or_introl J))as(A0 & _ & _ & Away);split;[lia|exact Away]).
+ destruct(Prefix _ _ _ Hit H Words)as(DataU & CacheU).
destruct(YdVd start u last h buf rv bs msg st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)BM ltac:(lia)
Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final & _).
pose proof(YdVe last ws bs pl msg _ _ item q Final LastData)as Eq;subst q.
destruct(YgTL start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h ws st item rv
M Base Root L PL B O A K F0 H Low Align LocalK R1 CacheU Ev)as(st' & New).
exists st';exact(Yc8c last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' item
(YP _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
+ destruct(Prefix _ _ _ Seen H Words)as(DataB & CacheB).
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(YjS input ctxt s0 k sys Yck before D Sys Site)as Eq.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N).
pose proof(YaN _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(YkJ6 input ctxt s0 k sys before mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h nib lower val ws item X st
D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq)ltac:(lia)Front PL B O A K F0 Bs Work CacheB DataB R1 Mark ltac:(lia))
as(top & next & P & Al' & Grow & Rmid & WC & DM).
pose proof Rmid as(Name' & _ & Ready' & _ & Gap' & _).
pose proof(Ready' top P)as Live'.
pose proof(Yc8c mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next
(YP _ _ _ _ Mark(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site)))Rmid ltac:(lia)K
(f_equal(@globals 64 _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit)
(fun a _=>f_equal(fun z=>memory z a)Exit))as Ru.
assert(Pu:Yo u top)by(change(Yo(Yl u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite <-Gu in Name'.
destruct(YdVd start u last top buf rv bs msg st ws pl(Ygy before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)BM ltac:(lia)
Align LocalK(YNv mid u ws bs pl msg _ next L Exit DM)(Yv3 mid u top ws next Exit WC)
Name' Size(QajU.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final & G).
pose proof(YdVe last ws bs pl msg _ _ next q Final LastData)as Equal;subst q.
destruct(YgTL start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top ws st next rv
M Base Root L PL B O A K F0 Pu ltac:(lia)Align LocalK Ru(Yv3 mid u top ws next Exit WC)Ev)as(st' & New).
exists st';exact(Yc8c last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next
(YP _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
Qed.
End QbDD.

Module QbDE.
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

 
Lemma YkJC {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64)X sources item st:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ykf s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Yalf s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
(forall p k,Ydz msg item p k ->forall q l,Ydu sources q l ->YS q l p k) ->
Yc72 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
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
End QbDE.

Module Qc4K.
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
Theorem YgHC input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item rv t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
Yah bs tx ->aligned 3 buf ->
Ydc en bs tx buf arr msg(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
(exists addr,Ya en(strlit "addr")addr /\YmU en tx addr) ->
YjJ en bs tx buf arr ->Ylr en bs bo buf(Ydu sources) ->
Ykf en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
Yl6 en msg ->YgI en ws bs pl msg X item ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
Ycgh en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
Yc72 en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
Ykf t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)
(Ygy en t X) ->
forall mid:state 64 HostMemory.HostMemory,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->
YUY mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Ygy en t X)sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Ord Align Workspace KB(addr & Key & ArgIx)Prot Peers LoopU Heads Data World Body Run Old Post mid Wmid.
assert(L:88<=w2n pl)by(change(w2n YF)with 2701132496 in Front;lia).
destruct(YTm en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X
(proj1 LoopU)Workspace ltac:(lia)ArrFloor ltac:(lia)B ltac:(pose proof(w2n_lt arr);lia))
as(origin & registry & Rr & ks & ns & ord & half & parts1 & records1 & zones1 & hp & r & ix & Named & Width & (Ix & _) & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ret & _).
pose proof(Yk1a en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item World Data Body)as Geometry.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(YbRp input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End & Work).
assert(LowWs:sourceBase<=w2n ws)by(pose proof(proj1 Work)as StartWs;change(w2n YF)with 2701132496 in StartWs;unfold sourceBase;lia).
pose proof(Ye4H en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r LowWs End Ord ltac:(lia)Prot Peers H Ret Geometry)as Route.
destruct(Ye44 en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Route)as(st & Res).
pose proof(Yg1z en ws bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X item hp LoopU Data World H)as Cache.
pose proof(Yv1 en ws bs pl msg X(Ydz msg item)item Data(fun p k J _=>J))as Exact.
destruct(Yk1b input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Ydz msg item)ws item st addr hp rv t
D Sys At Time U Pair Nib Front PL B O A K Align KB Key ArgIx Res Exact H Cache End Work Run)as(next & Result).
destruct(Yk2o input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
X ws item st addr hp rv t D Sys At Time U Pair Nib Front PL B O A K ltac:(lia)Align KB Key ArgIx Res Data H Cache End Work Run _ next Result)as(st' & New).
split;[exact L|exists ws,next;split;[exact Wmid|split]].
- pose proof Data as(_ & _ & _ & _ & _ & _ & _ & Owned).
refine(Yv1 t ws bs pl msg _ _ next Result _).
intros p len _[J|J];[left;exact(Owned p len J)|now right].
- apply(YkJC t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ sources next st' Post New).
destruct Result as(_ & _ & _ & _ & _ & _ & _ & Origin).
intros p len High q l S;destruct(Origin p len High)as[J|(_ & _ & Fresh & _)].
+ exact(proj1(proj1 Old p len J)q l(or_introl S)).
+ pose proof(proj1(Peers hp r ix H Ret Named Width Ix)q l S)as(_ & _ & Bound & _).
left;exact(N.le_trans _ _ _ Bound(Fresh hp H)).
Qed.
End Qc4K.

Module Qaxx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdD Qfd Qbb QaO QJO QaBI QcD QqW QY Qaz.
Import QZ QaD QB8 Qad7 Qaq QgA.
Open Scope N_scope.

 
Definition Yb7d(bs tab log buf a:word 64):Prop:=
(w2n log+YH<=w2n a /\w2n a+8<=w2n buf) \/
a=(bs+n2w 32)%w \/a=(tab+n2w 56)%w.

Definition YnR {F}(s t:state 64 F)bs tab log buf:=
forall a,Yb7d bs tab log buf a ->memory t a=memory s a.

Lemma YGc {F}(s t u:state 64 F)bs tab log buf:
YnR s t bs tab log buf ->YnR t u bs tab log buf ->YnR s u bs tab log buf.
Proof. intros A B a P;rewrite(B a P);exact(A a P). Qed.

Lemma YhGr {F}(sys after t:state 64 F)bs tab log buf env bo dir:
w2n log+YH<=w2n env ->w2n env+8<=w2n bo ->
w2n bo+88<=w2n dir ->w2n bo+88<=w2n buf ->
Y9c dir buf sys after ->Yfs after bs tab ->
YnR after t bs tab log buf ->
Yj t bo 24=Yj after bo 24 /\memory t env=memory after env /\
Y9c dir buf sys t /\Ywa t bs.
Proof.
intros L E B D Slab Root Keep.
split;[unfold Yj;apply Keep;left;rewrite Yq by(pose proof(w2n_lt buf);lia);lia|].
split;[apply Keep;left;lia|].
split.
- intros a Lo Hi;rewrite(Keep a);[exact(Slab a Lo Hi)|left;lia].
- exact(YjW9 after t bs tab Root(Keep _(or_intror(or_introl eq_refl)))
(Keep _(or_intror(or_intror eq_refl)))).
Qed.

 
Definition YBB(buf:word 64):word 64:=n2w(w2n buf-128).
Lemma YaTo(buf:word 64):128<=w2n buf ->w2n(YBB buf)+128=w2n buf.
Proof.
intros B;unfold YBB;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt buf);lia);lia.
Qed.
Lemma YhGA {F}(s:state 64 F)bs arr buf:
w2n(YE bs)<=w2n arr+128 ->w2n arr+128<=w2n buf ->
YeL s bs(YBB buf) ->YeL s bs arr.
Proof.
intros L H Rows hp items B R q I b n Seg.
pose proof(Rows hp items B R q I b n Seg)as A.
unfold YS,Yc5 in *;rewrite YaTo in A by lia;lia.
Qed.
End Qaxx.

Module Qa1e.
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
Import QauF Qaxx QNj Qa9 QOS QbW QgA QcP QaR QN Qaq Qar Qaz QqW QaBk Qeu QaT Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiSt {F}(s:state 64 F)tx specs fresh:
YbT s tx ->List.Forall2(YaP s tx)specs fresh ->
(forall spec,List.In spec specs ->List.In spec tx_rows) ->
forall q,List.In q fresh ->w2n tx+72<=w2n(Yv q).
Proof.
intros O B;induction B as[|spec r rest rs Bind More IH];intros Sub q I;[contradiction|].
destruct I as[<-|I].
- exact(O spec _(Sub spec(or_introl eq_refl))(proj2(proj1 Bind))).
- apply IH;[intros i J;apply Sub;right;exact J|exact I].
Qed.

Definition band_owns owns bs buf:=YOL owns(YE bs)(YBB buf).
Theorem Yd8E {F}(s:state 64 F)bs tx msg fence first owns buf:
YaR s bs tx msg fence first owns ->Yq4 msg tx s ->
88<=w2n(YE bs) ->w2n(YE bs)+64<=w2n buf ->w2n buf<=w2n tx ->
YeL s bs(YBB buf) ->
YaR s bs tx msg fence first(band_owns owns bs buf).
Proof.
intros(h & os & fs & ws & Ptr & A & Max & B & T & Fm & M & H & Bs & Ts & O & R & W & Group & ND & Bounds)
((WA & WK) & Tx)Low Fit End Rows.
pose proof(YaTo buf ltac:(lia))as Eq.
exists h,os,fs,ws;repeat match goal with |- _ /\ _ =>split;[assumption|]end.
split;[|split;[exact ND|intros b len[I|[-> ->]];[exact(Bounds b len I)|unfold Yc5;lia]]].
apply Yesl;[exact Group|].
assert(Warm:YcdD s msg fence)by(intros i[->| ->];lia).
intros q I b len Seg.
pose proof(Ytj s h q b len(YaO s h q(proj1(proj1 Group q I)))Seg)as L.
apply in_app_or in I as[J|J].
- apply in_app_or in J as[K|K].
+ assert(Go:forall r,List.In r os ->Yay s h r).
{ intros r Ir;assert(Ir0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
exact(proj1(proj1 Group r Ir0)). }
exact(Rows h os O Go q K b len Seg).
+ pose proof(YiSt s tx _ fs Tx R(fun _ i=>i)q K).
unfold YS,Yc5;lia.
- pose proof(Yfh9 s msg fence ws Warm W q J).
unfold YS,Yc5;lia.
Qed.
End Qa1e.

Module QatB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qox QJ Qa1e Qad7 Qaxx Qb9 QU QaK QZ Qa1 Qca QQ QiT QcO Qzr Qac QaR QN Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Definition band_state {F}(head:state 64 F)bs tx msg fence first owns tab log buf(x:state 64 F):=
YZ x bs tx msg fence first(band_owns owns bs buf) /\YnR head x bs tab log buf.

Lemma band_state_frame {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:
Yl y=Yl x ->
band_state head bs tx msg fence first owns tab log buf x ->
band_state head bs tx msg fence first owns tab log buf y.
Proof.
intros E(R & W);split;[exact(Ya1 x y bs tx msg fence first E _ R)|].
intros a A;rewrite(f_equal(@memory _ _)E:memory y=memory x);exact(W a A).
Qed.

Section Step.
Context {F:Type}(head:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop)(tab log buf:word 64).
Let I:=band_state head bs tx msg fence first owns tab log buf.

Theorem YhGF(x y:state 64 F):
mapped x ->Yce x ->Yfs head bs tab ->
w2n(YE bs)<=w2n buf ->w2n buf<=w2n tx ->
evaluate(YU,dec_clock x)=(None,y) ->I x ->
(forall mid fin,reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->Ya mid(strlit "done")(n2w 1) ->
evaluate(Ybv,mid)=(None,fin) ->Yl y=Yl fin ->I mid ->I fin) ->
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
reached YU(dec_clock x)Yz a ->eval a Yan=Some(ValWord(w2w op)) ->~Yer a op ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->I a ->I u) ->
I y.
Proof.
intros M Pl Seed Key End Run Ix Finish Dispatch.
destruct(Ya5x _ _(dec_clock x)y(proj1 M)(reached_root _ _)Run)as[(mid & fin & Visit & _ & Done & Frame & Call & Y)|(pc & u & Visit & Call & Y)].
- assert(E:Yl y=Yl fin)by(now rewrite Y).
exact(band_state_frame head fin y _ _ _ _ _ _ _ _ _ E
(Finish mid fin Visit Frame Done Call E(band_state_frame head x mid _ _ _ _ _ _ _ _ _ Frame Ix))).
- set(a:=Ybj(Ya2(dec_clock x))pc)in *.
assert(Ia:I a)by exact(band_state_frame head x a _ _ _ _ _ _ _ _ _ eq_refl Ix).
assert(E:Yl y=Yl u)by(now rewrite Y).
apply(band_state_frame head u y bs tx msg fence first owns tab log buf E).
destruct(YQv a u Call)as(op & Fetch).
destruct(classic(Yer a op))as[Test|Other];[|exact(Dispatch pc u op Visit Fetch Other Call E Ia)].
destruct Pl as(ev & rec & Fr & Low & Gap & St).
destruct Ia as(Rt & W).
split;[exact(proj1(YbL6 a u ev rec op bs tx msg fence first _ Test Fetch M Fr Low Gap St Call Rt))|].
destruct Rt as(hp & os & fs & ws & H & _ & Max & _ & Tx & Fm & Msg & Top & _).
destruct(YEK a u ev rec hp op Test Fetch M Fr Low Gap St H Max Call)as(_ & _ & Keep).
destruct Seed as(_ & _ & Bt & Tk).
intros p A;rewrite Keep;[exact(W p A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Step.
End QatB.

Module QaLo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdD Qfd Qbb QaO QJO QaBI QcD QqW QY Qaz.
Import QZ QaD QB8 Qad7 Qaq QgA.
Import Qaxx QaJM Qrk Qv9.
Open Scope N_scope.

Lemma YxV {F}(s t:state 64 F)bs tab log buf:
Yfs s bs tab ->YnR s t bs tab log buf ->Yfs t bs tab.
Proof.
intros(Slot & Root & H)Keep;split;[|split;[|exact H]].
- unfold Yj;rewrite(Keep _(or_intror(or_introl eq_refl)));exact Slot.
- unfold Yd5,Yj;rewrite(Keep _(or_intror(or_intror eq_refl)));exact Root.
Qed.

Lemma YhGe {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling:
YEc s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
floor<=w2n dir.
Proof.
intros(h & parts & records & zones & old & fresh & ix & _ & _ & _ & _ & _ & _ & _ &
_ & _ & _ & _ & _ & _ & _ & (Lo & _) & _);exact Lo.
Qed.

Theorem YftE {F}(sys after t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns env tab:
system_builder_geometry sys bs tx arr buf floor ->
w2n bo+88<=w2n arr ->w2n log+YH<=w2n env ->w2n env+8<=w2n bo ->
Yfs sys bs tab ->YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t ->
YnR sys after bs tab log buf ->YnR after t bs tab log buf ->
YeL t bs(YBB buf) ->
Yj t bo 24=Yj after bo 24 /\memory t env=memory after env /\
Y9c dir buf sys t /\YeL t bs arr /\Ywa t bs.
Proof.
intros Geo BA Low Room Seed(_ & Cat & _)Init Keep Rows.
pose proof(YhGe _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cat)as D.
destruct Geo as[_ _ Key Buf _ _ Floor].
assert(Slab:Y9c dir buf sys after)by(intros a A B;apply Init;left;lia).
destruct(YhGr sys after t bs tab log buf env bo dir Low Room ltac:(lia)ltac:(lia)Slab
(YxV _ _ _ _ _ _ Seed Init)Keep)as(O & E & S & R).
exact(conj O(conj E(conj S(conj(YhGA t bs arr buf ltac:(lia)Buf Rows)R)))).
Qed.
End QaLo.

Module QcvG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qb3g Qa9x Qbb QON Qcq QY QT QU QQ QuG Qa9 QbW QmF QaG QaR Qaq Qar Qfv QaO Qad Qbm QaT Qcd Qae.
Import Qa5t.
Import QaUw.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Local Abbreviation setter := (Yh guestFn_htab_set).

Import Qad7 QZ Qaz.
Lemma Ylg9 {F}(s:state 64 F)bs tx dst old fresh tab:
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YagF s bs tx dst ->
Yfs s bs tab ->
exists front item post,old++fresh=front++item::post /\Yv item=dst /\
exists q,List.In q front /\Yv q=tab.
Proof.
intros Block Tx Mark(Slot & _).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre & tail & Pre & Last & Eold).
destruct(Ybg s bs block_rows pre(Build_record_table 32 20 24 32)
Pre ltac:(right;right;right;left;reflexivity))as(l & q & u & Eq & ((_ & Q) & _)).
change(Yj s bs 32=Word(Yv q))in Q.
assert(Addr:Yv q=tab)by congruence.
assert(InQ:List.In q pre)by(rewrite Eq;apply in_elt).
destruct Mark as[D|(spec & Tin & Mut & D)].
- inversion Last as[|spec r sl ol Br Bnil];subst.
inversion Bnil;subst.
pose proof(proj2(proj1 Br))as Hit.
change(Yj s bs 72=Word(Yv r))in Hit.
exists(l++q::u),r,fresh;split;[rewrite <-app_assoc;reflexivity|split;[congruence|exists q;auto]].
- destruct(Ybg s tx _ _ spec Tx Tin)as(prefix & item & rest & E & ((_ & W) & _)).
exists(old++prefix),item,rest;split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|]].
exists q;split;[apply in_or_app;left;rewrite Eold;apply in_or_app;now left|exact Addr].
Qed.

Theorem YdFH {F}(s t:state 64 F)bs tx msg fence first dst key value ret tab(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
YagF s bs tx dst ->YaLm s owns dst key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Yfs s bs tab ->
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
Yj t tab 56=Yj s tab 56.
Proof.
intros BsOwn TxOwn FenceOwn M(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Supported ArgD Key Val Run Seed.
destruct(Ylg9 s bs tx dst old fresh tab Block Tx Slot Seed)as(front & target & post & Rows & Di & q0 & Iq & Aq).
set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold tail;rewrite Rows,<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
pose proof(Supported hp target Ptr ltac:(congruence)Rt)as Rq.
assert(Ne:forall q,List.In q(front++tail) ->Yv target<>Yv q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv front)(map Yv tail)(Yv target)ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(Yz2 s hp owns _(target::front++tail)
(fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(Ygm6 s t hp owns target(front++tail)key value ret Rq Group Ne Bounds Ptr A Max M ltac:(congruence)Key Val Run)
as(top & arrays & P & Al & Span & Origin & Members & Keep).

split;[intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)|].
unfold Yj;apply(Keep tab 88).
- right;exists q0;split;[apply in_or_app;now left|left;auto].
- destruct Seed as(_ & _ & _ & End).
unfold YA;rewrite Yq by(pose proof(w2n_lt(YE bs));lia);lia.
Qed.
End QcvG.

Module QcKr.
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
Import QdV QaA Qtj Qa9x QcYE QaUw Qbh6 Qpa Qas QY QT QU QbC QZ Qb5 QaI QQ QlT Qn5 Qbn Qac QN Qaq Qar QwS QaO QfG Qad Qeu QaT Qcd.
Import Qa5t QlY Qsk.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QcvG QaV5 Qad7 QcD QaR QaWZ.
Lemma YeIr {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop)outer:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
YagF s bs tx dst ->mark_key s dst key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yfs s bs outer ->Yfs t bs outer.
Proof.
intros B T F0 M R Slot Target D K V Run Seed.
destruct(YdFH s t bs tx msg fence first dst key value ret outer owns B T F0 M R Slot
(YaaE s owns dst key Target)D K V Run Seed)as(W & E).
destruct Seed as(Name & Root & Low & High).
split;[unfold Yj;rewrite(W bs 80 _ B);[exact Name|unfold YA;rewrite Yq by(pose proof(w2n_lt outer);lia);lia]|].
unfold Yd5 in *;rewrite E;auto.
Qed.
Lemma Yhk8 {F}phase(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)outer name key:
YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Yfs s bs outer ->mapped s ->account_key_phase phase s tx key ->Ya s(strlit name)key ->
evaluate(YdR 8 name,s)=(None,t) ->Yfs t bs outer.
Proof.
intros Before B Tx F0 Seed M Ready K Run.
pose proof Before as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(Yhk3 phase s tx key hp H A Ready)as(tab & Slot & Target).
destruct(YkP s t 8 name tx tab key(proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 8=Word tab)by(change(Yj(Yl en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & R & Row & Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(YhL s en h r Entry Row)Q)). }
change(Yfs(Yl t)bs outer);rewrite Exit.
exact(YeIr en fin bs tx msg fence first tab key(n2w 1)ret owns outer
B Tx F0 Me(YUd s en _ _ _ _ _ _ Entry Before)
(or_intror(ex_intro _(Build_record_table 8 20 24 32)(conj(or_introl eq_refl)(conj(or_introl eq_refl)SlotE))))TargetE T Key V Body
ltac:(change(Yfs(Yl en)bs outer);rewrite Entry;exact Seed)).
Qed.
Lemma YhMe {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)outer key result:
YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Yfs s bs outer ->mapped s ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->Yfs t bs outer.
Proof.
intros Before B Tx F0 Seed M Ready K Run.
pose proof Before as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & Bs & _).
destruct(Ybn9 s bs key hp H A Ready)as(tab & Slot & Target).
destruct(Yoj s t bs tab result(proj1 M)Bs Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & R & Row & Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(YhL s en h r Entry Row)Q)). }
change(Yfs(Yl t)bs outer);rewrite Exit.
exact(YeIr en fin bs tx msg fence first tab key(n2w 1)ret owns outer
B Tx F0 Me(YUd s en _ _ _ _ _ _ Entry Before)
(or_introl SlotE)TargetE T Key V Body
ltac:(change(Yfs(Yl en)bs outer);rewrite Entry;exact Seed)).
Qed.
End QcKr.

Module Qbz6.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import Qi7 QdV QaA QaB QcKr Qa1e Qad7 Qaxx QfR Qcp Qas QY QT QX0 QU QcD Qan QZ Qaj QRr Qg6 QMX QQ QbZ Q8H Qsk Qn5 QKg Qv3 Q0P QOR QTy Qab Qai Qip QJ QfY Qac QgA Qaa Qbf QaG QaR QKO QN Qaq QG Qaz Qad Qbo Qvr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YaZY {F} bs outer(s t:state 64 F):
Yl t=Yl s ->Yfs s bs outer ->Yfs t bs outer.
Proof. intros E Z;change(Yfs(Yl t)bs outer);rewrite E;exact Z. Qed.

Lemma YdVT {F}(s t:state 64 F)bs outer tx msg fence first hp owns:
YZ s bs tx msg fence first owns ->Yo s hp ->
w2n(YE bs)+64<=w2n tx ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yfs s bs outer ->Yfs t bs outer.
Proof.
intros(h & os & fs & ws & H & _ & _ & L & T & F1 & F2 & F3 & _)P Key Words(Handle & Root & B & E).
unfold Yo in H,P;rewrite P in H;injection H as <-.
unfold Yfs,Yd5,Yj in *;pose proof(w2n_lt hp).
rewrite !Words by(rewrite Yq by lia;lia);auto.
Qed.

Theorem Yk4E {F} root(start s t:state 64 F)outer key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>YZ u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->
RM s ->RO s ->Yfs s bs outer ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
YeJ s bs key ->Ya s(strlit "addr")key ->
YFA root start(fun u=>RM u /\RO u /\Yfs u bs outer) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\Yfs t bs outer.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(conj(Ycd s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(YgR s t _ _ _ _ _ _ Frame TablesO)(YaZY bs outer s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycd s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(YgR s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(YaZY bs outer s mark Entry Fz)as Fm.
assert(Tz:RM marked /\RO marked).
{ destruct(YhW s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- split;[exact(proj1(Y5F mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yc0D mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(Yanh mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(Yc0C mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(YhMe mark marked bs tx msg fence first owns outer key value TmO BsR TxR MsgR Fm Mm(YhW s mark bs key Entry Phase)Key Write)as Fz2.
destruct Tz as(Tz & TzO).
pose proof(Ycd marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(YgR marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(YaZY bs outer marked before Next Fz2)))Read)as(Wd & WdO & WdF).
exact(conj(Ycd done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(YgR done_ t _ _ _ _ _ _ Exit WdO)(YaZY bs outer done_ t Exit WdF))).
Qed.

Local Definition optional_tail_t:=Ymp(Yh guestFn_get_account_optional).
Theorem Yg26 {F} root(start s t:state 64 F)outer key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>YZ u bs tx msg fence first owns in
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->
RM s ->RO s ->Yfs s bs outer ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
YFA root start(fun u=>RM u /\RO u /\Yfs u bs outer) ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\Yfs t bs outer.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaB(YdR 8 "addr")optional_tail_t s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
destruct(YbhW true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO & _).
pose proof(Yhk8 true s u bs tx msg fence first owns outer "addr" key TablesO BsR TxR MsgR Fz Ms Phase Addr Mark)as Fu.
pose proof(YX0 s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(conj(Ycd u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(YgR u t _ _ _ _ _ _ Same RuO)(YaZY bs outer u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycd u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YgR u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(YaZY bs outer u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark & _).
destruct(YbhW false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO & _).
pose proof(Yhk8 false mark marked bs tx msg fence first owns outer "addr" key RmO BsR TxR MsgR Fm Mm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))AddrM MarkM)as Fmk.
pose proof(YX0 mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(YhW u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(Yk4E root start marked last outer key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ
(YCw mark marked key AddrM MarkM)Witness Read)as(Lm & Lo & Lf).
exact(conj(Ycd last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(YgR last t _ _ _ _ _ _ Exit Lo)(YaZY bs outer last t Exit Lf))).
Qed.

Lemma YhqW input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)outer:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
w2n YF<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
w2n(YE bs)+64<=w2n tx ->YFA(Yh guestFn_get_account)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first owns /\Yfs u bs outer).
Proof.
intros D start Root U P Run Low Sponge P88 KeyGap en last v AtW(Rm & Ro & Fz)Read.
destruct(Yde9 input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl & Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(YdVT en last bs outer tx msg fence first hp owns Ro H KeyGap Keep Fz).
Qed.
Theorem YhuY input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first outer(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>YZ u bs tx msg fence first owns in
reached QG.entry_call start root scope ->
reached root scope(Yh guestFn_get_account)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yfs s bs outer ->w2n(YE bs)+64<=w2n tx ->YFA root scope(fun u=>RM u /\RO u /\Yfs u bs outer) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\Yfs t bs outer.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Seed KeyGap Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YKR input ctxt initial k root scope s t ret(fun u=>RM u /\RO u /\Yfs u bs outer)D Root Visit(conj Tables(conj TablesO Seed))_ _ _ _ Run).
- intros u v E(A & B & C);exact(conj(Ycd u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(YgR u v bs tx msg fence first owns E B)(YaZY bs outer u v E C))).
- intros u(Live & _);destruct Live as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A & B & C)Fr;split;[exact(YHi u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(YsX u v bs tx msg fence first owns hp next B Fr)|]].
exact(YdVT u v bs outer tx msg fence first hp owns B(table_heap_before _ _ _ _ Fr)KeyGap(fun a _ H=>table_older_words _ _ _ _ Fr a H)C).
- intros en last v At Fr Ad(A & B & C)Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(YhW s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Yg26 root scope en last outer key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.

Theorem Ya1F input ctxt initial k en z ret lower outer buf baseLog region bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n YF<=w2n bs ->
forall key,account_key_phase true en tx key ->YeJ en bs key ->Ya en(strlit "addr")key ->
YZ en bs tx msg fence first(band_owns region bs buf) ->
Yfs en bs outer ->w2n(YE bs)+64<=w2n baseLog ->w2n baseLog<=w2n buf ->w2n buf<=w2n tx ->
YZ z bs tx msg fence first(band_owns region bs buf) /\
YnR en z bs outer baseLog buf.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka Rt Seed Gap L B.
set(owns:=band_owns region bs buf)in *.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ en bs tx msg fence first O)by exact(Yp6 en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)
as(RMz & ROz & Fz).
split;[exact(Yd8 z bs tx msg fence first owns O ROz(fun b len Own=>or_introl Own))|].
pose proof Seed as(Name & Root & Bt & Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YE bs),(Yc5(YE bs)(YBB buf)).
split;[left;right;auto|unfold YA,Yc5;rewrite YaTo by lia;lia].
- apply Fz;split;[rewrite Yq by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YA;rewrite Yq by(pose proof(w2n_lt outer);lia);lia].
- destruct(YhuY input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first outer O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka Seed ltac:(lia)
(YhqW input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O outer D At U P Run Low Sponge P88 ltac:(lia))Run)
as(_ & _ & _ & Final & _).
exact(eq_trans Final(eq_sym Root)).
Qed.
End Qbz6.

Module QbHe.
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
Import QdV QaUw Qa5t Qbh6 QaOH Qcp Qas QY QT QU QlY QaI QQ QJ Qac Qnu QaG QaR QN Qaq Qar QHF QaO Qad Qcd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.


Import Qi7 QdV QaA QaB Qa1e Qad7 Qaxx QfR Qcp Qas QY QT QX0 QU QcD Qan QZ Qaj QRr Qg6 QMX QQ QbZ Q8H Qsk Qn5 QKg Qv3 Q0P QOR QTy Qab Qai Qip QJ QfY Qac QgA Qaa Qbf QaG QaR QKO QN Qaq QG Qaz Qad Qbo Qvr.

Import Qbz6 QcKr Qnu.
Section Owner.
Variable outer:word 64.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>YZ x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:S.
Local Abbreviation P:=(fun x:S=>Yfs x bs outer /\frozen O bs origin x).
Lemma YeOw(s t en fin:S)base off key ret:
mapped s ->Yl en=Yl s ->Yl t=Yl fin ->
YeR s base off 20 key ->
(forall tab,Yaj s base off tab ->YagF en bs tx tab /\Ya en(strlit "t")tab) ->
Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
Own s /\P s ->Own t /\P t.
Proof.
intros M Entry Exit(hp & r & H & Slot & R & W & Q)Pick Key V Body(Tables & Seed & I).
destruct(Pick _ Slot)as(A & T).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Target:mark_key en(Yv r)key).
{ exists hp,r;split;[change(Yo(Yl en)hp);now rewrite Entry|].
exact(conj eq_refl(conj(YhL s en hp r Entry R)(or_intror Q))). }
destruct(YaIs en fin bs tx msg fence first _ key(n2w 1)ret O BsR TxR MsgR Me
(Yui s en bs tx msg fence first O Entry Tables)A(YaaE en O _ key Target)T Key V Body)
as(Final & Protected & _).
split;[exact(Yui fin t bs tx msg fence first O Exit Final)|].
split.
- apply(YaZY bs outer fin t Exit).
exact(YeIr en fin bs tx msg fence first _ key(n2w 1)ret O outer BsR TxR MsgR Me
(Yui s en bs tx msg fence first O Entry Tables)A Target T Key V Body
(YaZY bs outer s en Entry Seed)).
- refine(frozen_owned O bs origin s t _ I);intros b len a B C.
rewrite(f_equal memory Exit:memory t=memory fin), (Protected b len a B C), (f_equal memory Entry:memory en=memory s);reflexivity.
Qed.

Theorem YgT3 root(start s t:S)key ret:
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->
YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached root start after_block_read x ->RM x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x /\P x ->RM y /\Own y /\P y) ->
Own s /\P s ->RM t /\Own t /\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(Y6t bs pl rows n bo arr tx log builder msg fence first root start Map
(fun x=>Own x /\P x)_ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E(O0 & I0);split;[exact(Yui x y bs tx msg fence first O E O0)|].
exact(conj(YaZY bs outer x y E(proj1 I0))(frozen_frame O bs origin x y E(proj2 I0))).
- intros x y addr(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _)_ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(YkP x y 8 "addr" tx(Yv row)addr
(proj1 M)Ts Slot A Mark)as(en & fin & rv & T & Arg & V & Entry & Body & Exit).
refine(YeOw x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(Yj(Yl en)tx 8=Word(Yv row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _)_ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(Yoj x y bs(Yv row)val(proj1 M)Bs Slot Mark)
as(en & fin & rv & arg & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as <-.
refine(YeOw x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[left|exact T].
change(Yj(Yl en)bs 72=Word(Yv row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
Theorem YbjP input ctxt initial k en z ret lower outer buf baseLog region bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n YF<=w2n bs ->
forall key,YeR en tx 8 20 key ->YeR en bs 72 20 key ->Ya en(strlit "addr")key ->
YZ en bs tx msg fence first(band_owns region bs buf) ->
Yfs en bs outer ->w2n(YE bs)+64<=w2n baseLog ->w2n baseLog<=w2n buf ->w2n buf<=w2n tx ->
YZ z bs tx msg fence first(band_owns region bs buf) /\
YnR en z bs outer baseLog buf.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka Rt Seed Gap L B.
set(owns:=band_owns region bs buf)in *.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ en bs tx msg fence first O)by exact(Yp6 en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
assert(G:w2n(YE bs)+64<=w2n tx)by lia.
set(R:=fun x=>Yak x bs pl rows n bo arr tx log builder msg fence first /\
YZ x bs tx msg fence first O /\Yfs x bs outer /\frozen O bs en x).
assert(Post:R z).
{ refine(YKR input ctxt initial k(Yh guestFn_get_account)en en z ret R
D At(reached_root _ _) (conj RM(conj RO(conj Seed(fun a _=>eq_refl))))_ _ _ _ Run).
- intros u v E(A & X & C & Y);exact(conj(Ycd u v bs pl rows n bo arr tx log builder msg fence first E A)
(conj(YgR u v bs tx msg fence first O E X)(conj(YaZY bs outer u v E C)(frozen_frame O bs en u v E Y)))).
- intros u((hp & os & fs & ws & H & Al & Max & BL & TL & MF & Fst & Limit & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(A & X & C & Y)Fr;split;[exact(YHi u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(YsX u v bs tx msg fence first O hp next X Fr)|split]].
+ exact(YdVT u v bs outer tx msg fence first hp O X(table_heap_before _ _ _ _ Fr)G(fun a _ H=>table_older_words _ _ _ _ Fr a H)C).
+ intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a X(table_heap_before _ _ _ _ Fr)T));exact(Y a T).
- intros u v rv Site Eq Ad(A & Rest)Opt.
refine(YgT3 outer bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR en
_ en u v key rv(path_mapped _ _ _ _ M At)Site A(Ynf en u tx 8 20 key Eq Kp)
(Ynf en u bs 72 20 key Eq Kb) (Ad key Ka)Opt _ Rest).
intros x y val W Rx Read(X & C & Y).
destruct(YhqW input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O outer
D At U P Run Low Sponge P88 G x y val W(conj Rx(conj X C))Read)as(Ay & Xy & Cy).
exact(conj Ay(conj Xy(conj Cy(proj2(proj2(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en
D At U P Run Low Sponge P88 x y val W(conj Rx(conj X Y))Read)))))). }
destruct Post as(_ & ROz & (_ & Final & _) & Fz).
split;[exact(Yd8 z bs tx msg fence first owns O ROz(fun b len Own=>or_introl Own))|].
pose proof Seed as(Name & Root & Bt & Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YE bs),(Yc5(YE bs)(YBB buf)).
split;[left;right;auto|unfold YA,Yc5;rewrite YaTo by lia;lia].
- apply Fz;split;[rewrite Yq by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YA;rewrite Yq by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End QbHe.

Module QbdB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qi7 Q4u QaAl Qkh Qaa3 QaCJ QJf Q3j QjB QhC QaBY QJ3 QbYd QeD QbGS QbOV QbrB QajX QCE QY QT Qke Qan Qp7 QZ Qaj Qm4 QaD Qhk QaV Qp1 QdN Qeg QQ QtA Qa6 QbS Qgf Qab Qai QJ QaW Qcn Qaa QN QkW QG QBl Qeu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import QatB QaLo QbHe Qbz6 Qad7 Qaxx QaGY Qac QmP Qni Qaz.
Lemma Y2K {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k Yie ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf y.
Proof.
intros(_ & _ & Bt & Tk)Gap EndBuf Dom Byte Keys Words(R & W).
split;[exact(Yiz x y bs tx msg fence first _ R Dom Byte Keys Words)|].
pose proof R as(h & _ & _ & _ & _ & _ & Hi & _ & Tx & Fm & M & Top & _).
change(w2n h<=scratchStart)in Hi.
intros a A;rewrite Words;[exact(W a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem YhGB input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
Ycv bs tx msg fence first h target ->YbT h tx ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
let P:=fun s=>band_state head bs tx msg fence first region tab log buf s /\
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\
YeG h s bs tx msg fence first /\rj_inv h ev rec tail l bs tx msg fence first s /\
Yee s bs pl rows n bo arr tx log builder msg fence first /\
exists a b,YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Seed KeyGap LogBuf EndBuf P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(_ & _ & _ & J0 & Ix0 & _).
refine(YaD3 body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_ & _ & _ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cc & Rows & Rec & J & Ix & a & b & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(band_state_frame head x y bs tx msg fence first region tab log buf F Cc)|].
split;[exact(YcK x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Rows)|].
split;[exact(Yt6 h x y _ _ _ _ _ F Rec)|].
exact(conj(Yi0 x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(Yjw x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(Yix x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx(Cc & Rows & Rec & J & Ix & a & b & L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
destruct(Ysx stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split;[exact(Y2K head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom Byte
(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))Words Cc)|].
split;[exact(Yahz stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr St Call Flow Before After Rows)|].
split;[exact(YaDB stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(YsC x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(Yqa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(ex_intro _ a(ex_intro _ b(proj2(YrN stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))))).
- intros en z v Site(mid & Fee & Eq)Key(Cc & Rows & Rec & J & Ix & a & b & L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeK en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
destruct TK as[Sep|TK].
{ assert(Mode:YdQ en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
destruct(Ya1F input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1 L)Floor target Kp Kb Key(proj1 Cc)
(YxV head en bs tab log buf Seed(proj2 Cc))KeyGap LogBuf EndBuf)as(New & Frame).
split;[exact(conj New(YGc head en z bs tab log buf(proj2 Cc)Frame))|].
split;[exact(YavV input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor Before After target Kp Kb Key Rows)|].
destruct(Y4R input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg & High).
split;[exact(YpL h en z _ _ _ _ _ Rec Reg)|].
split;[exact(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(Yaiy input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(I & Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:YbT en tx).
{ apply(Yhg h en tx Fields).
intros spec I;pose proof(YBv spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp & _ & _ & _ & _ & _ & Max & _ & Tf & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max.
unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Ysx Ytv h mid ev rec 2%nat None eq_refl
(path_mapped _ _ _ _ M Root)Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YQl h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YkJ en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(YaDJ input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)
as(Iz & Linked & _ & Protected & Pass & Marks & Words).
pose proof(YbMA en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
destruct(YbjP input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1 L)Floor target Kp Kb Key(proj1 Cc)
(YxV head en bs tab log buf Seed(proj2 Cc))KeyGap LogBuf EndBuf)as(New & Frame).
split;[exact(conj New(YGc head en z bs tab log buf(proj2 Cc)Frame))|].
split;[exact(Yb85 input ctxt s0 k lower sys en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items target v
D M Sys Visit U V Rows Before After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(YpL h en z _ _ _ _ _ Rec _);intros owns O;exists owns;exact(conj(Pass owns O)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End QbdB.

Module QcKs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qkh Qaa3 QJf Qcai QjB Qc0T QeD QaGY QCE QY QT Qan Qp7 QaK Qaj QaD QaV Qp1 QdN QQ Qa6 QbS Qgf Qab Qai Qcf QJ Qcn Qac Qaa QN QG Qeu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import QbdB QatB Qad7 Qaz.
Theorem YhGC input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
Ycv bs tx msg fence first s target ->YbT s tx ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Lo J Ix L Seed KeyGap LogBuf EndBuf Prefix Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Both:forall h y r,reached main sys(Yh guestFn_op_selfbalance)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_selfbalance,h)=(r,y) ->Yaf r ->
Ya0 y ev rec /\band_state head bs tx msg fence first region tab log buf y /\
Ybs y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{
intros h y r Site Eq Run Good.
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & (_ & Lh) & Ih).
pose proof(YcK s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
assert(RegH:YeG s h bs tx msg fence first).
{ refine(Yt6 s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:YbT h tx).
{ apply(Yhg s h tx Fields);intros;unfold Yj;now rewrite Mem. }
pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Prefix)as Cache.
assert(Id:YeG h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(YhGB input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items head region tab buf
D Sys Site U V Time Floor Order Before After N Lim Ch Th(Yk7 bs tx msg fence first s h target RegH TK)FieldsH Seed KeyGap LogBuf EndBuf
(conj Cache(conj Bh(conj Id(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh)))))))Run Good)as(Cy & By & _ & Jy & _).
exact(conj(proj1(proj1(proj1 Jy)))(conj Cy By)). }
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_ & Dom & Byte & Keys & _)]Words Old.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Old).
- exact(Y2K head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom Byte Keys Words Old). }
refine(proj1(proj2(Y6d Q Keep main sys s t ev rec 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
(or_introl eq_refl)At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r S E R G;destruct(Both h y r S E R G)as(A & C0 & B);exact(conj B(conj C0 A)).
Qed.
End QcKs.

Module QcvH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qata Qadj QZS QatB Qad7 QU QaK QZ Qa1 Qca Qnz QQ QcO QJ Qac Qni Qaa QN QG Qaz Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import SourceSemantics.
Definition YcIg(op:word 64):Prop:=Yavl op=true \/ YaGN op=true.

Theorem YhF2 input ctxt s0 k(head a out:state 64 HostMemory.HostMemory)bs tx msg fence first(owns:word 64->N->Prop)tab log buf op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->
Yce a ->Yfs head bs tab ->w2n(YE bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
owns(n2w 88)(w2n bs+80-88) ->YcIg op ->eval a Yan=Some(ValWord op) ->
evaluate(Yz,a)=(None,out) ->
band_state head bs tx msg fence first owns tab log buf a ->band_state head bs tx msg fence first owns tab log buf out.
Proof.
intros D start Site(ev & rec & Fr & Low & Gap & St) (_ & _ & Bt & Tk)Key Before End Pfx Check Fetch Call(Rt & Old).
destruct(Y3B input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof Rt as(hp & _ & _ & _ & H & _ & Hi & _ & Tx & Fm & M & Top & Bs & _).
rewrite Bs in B;injection B as <-.
change(w2n hp<=scratchStart)in Hi.
assert(Frame:(forall j,List.In j Yie ->FLOOKUP(globals out)j=FLOOKUP(globals a)j) /\
forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory out p=memory a p).
{ destruct Check as[C|C].
- exact(proj2(YbTW input ctxt s0 k a out ev rec op ws D Site C Fetch Fr Low Gap St W Call)).
- exact(proj2(Yauz input ctxt s0 k a out ev rec op ws D Site C Fetch Fr Low Gap St W Call)). }
destruct Frame as(Keys & Keep).
split.
- destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
apply(YbTX a out bs tx msg fence first _ _(w2n ws+640)Rt Rt(or_introl Pfx)Fit);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros h Hp x X Y;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-;exact(Keep x X ltac:(lia)).
- intros p A;rewrite <-(Old p A);apply Keep;destruct A as[Inside|[-> | -> ]];
try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Definition YfsM {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf :=
let I:=band_state head bs tx msg fence first owns tab log buf in
(forall mid fin,reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
Ya mid(strlit "done")(n2w 1) ->evaluate(Ybv,mid)=(None,fin) ->
Yl y=Yl fin ->I mid ->I fin) /\
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
reached YU(dec_clock x)Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YcIg(w2w op) ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->I a ->I u).

Theorem YfsN input ctxt s0 k(head x y:state 64 HostMemory.HostMemory)bs tx msg fence first(owns:word 64->N->Prop)tab log buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YU(dec_clock x) ->mapped x ->
Yce x ->Yfs head bs tab ->w2n(YE bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
owns(n2w 88)(w2n bs+80-88) ->evaluate(YU,dec_clock x)=(None,y) ->
band_state head bs tx msg fence first owns tab log buf x ->
YfsM head x y bs tx msg fence first owns tab log buf ->
band_state head bs tx msg fence first owns tab log buf y.
Proof.
intros D start At M Pl Seed Key Before End Pfx Run Ix(Finish & Dispatch).
apply(YhGF head bs tx msg fence first owns tab log buf x y M Pl Seed ltac:(lia)End Run Ix Finish).
intros pc u op a Site Fetch NotPlaced Call E Ia.
destruct(classic(YcIg(w2w op)))as[Check|Other].
- assert(Pa:Yce a).
{ destruct Pl as(ev & rec & Fr & Lo & Gap & St);exists ev,rec;exact(conj Fr(conj Lo(conj Gap St))). }
exact(YhF2 input ctxt s0 k head a u bs tx msg fence first owns tab log buf(w2w op)
D(Yn _ _ _ _ _ _ At Site)Pa Seed Key Before End Pfx Check Fetch Call Ia).
- exact(Dispatch pc u op Site Fetch NotPlaced Other Call E Ia).
Qed.
End QcvH.

Module QcKt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQB QaYQ QcvH QatB Qa6Y QaSC QaDT QcvB Qj2 Qad7 Qho QCm QjJ Qcah Qbb Qcq QY QT QU Qan QaK QZ Qa1 Qca QQ QaQ Qa6 Qai QcO QJ Qac Qni Qaa QN Qih QG Qaz QaO Qad Qahp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import SourceSemantics.

 
Lemma YebW {F}(head s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)tab log buf:
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp a,Yo s hp ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->
Y9b bs log a ->YNi bs a ->memory t a=memory s a) ->
band_state head bs tx msg fence first owns tab log buf s ->
band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros(_ & _ & Bt & Tk)Gap Hi End Pfx K Keys Dom Byte W(Rt & Old).
pose proof Rt as(h & _ & _ & _ & Ptr & _ & _ & _ & Tx & Fm & M & Top & _).
pose proof(w2n_lt h)as Cap.
split.
- apply(YcDO s t bs tx msg fence first _ _ Rt Rt(or_introl Pfx) (or_introl K)ltac:(unfold Yah;split;lia));
[apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte| |].
+ intros row In;unfold Yj;apply(W h _ Ptr).
all: assert(Off:record_offset row+8<=56 \/record_offset row=72)
by(apply in_app_or in In as[Orig|[<-|[]]];[left;pose proof(Yif 56 block_rows eq_refl row Orig);lia|right;reflexivity]).
all: unfold Y9b,YNi;rewrite Yq by lia;lia.
+ intros hp H a L A Safe;apply(W hp _ H);[lia|exact A|intros _ _;exact Safe|right;lia].
- intros a P;rewrite <-(Old a P);apply(W h _ Ptr).
all: unfold Y9b,YNi;destruct P as[Inside|[-> | -> ]];try rewrite Yq by lia;lia.
Qed.

Definition YebU {F}(s:state 64 F)(op:word 8):Prop:=
w2n op=64 \/ (YjQ op \/w2n op=92) \/Yl4 s(w2n op).

Theorem YhGu input ctxt s0 k sys head s t lower(op:word 8)bs pl rows n bo arr tx log buf address msg fence first lo(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->
Yho start pl ->YKG start pl ->w2n pl+64<=w2n bs ->w2n YF<=w2n bs ->
Yce s ->Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
YebU s op ->eval s Yan=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->
band_state head bs tx msg fence first owns tab log buf s ->
band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros D start main M U P Root Path At Time Fund Digits KeyFloor PL Sp Pl Seed Key Hi End Pfx K Kind Fetch Run I.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj1 I)as(h & os & fs & ws & Ptr & _ & Max & Bt & Tx & Gap & Mt & Top & Bs & _).
change(w2n h<=scratchStart)in Max.
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
destruct Kind as[Hash|[Ar|MemOp]].
- unfold w2w in Fetch;rewrite Hash in Fetch.
destruct Pl as(ev & rec & Fr & Low & Ge & St).
destruct(Yauy start s t ev rec _ bs M(Yn _ _ _ _ _ _ Root Site)
ancestor_byte_checked Fetch Fr Low Ge St Bs ltac:(lia)Run)as(_ & Keys & Mem).
refine(YebW head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H _ Bound _ Away;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;apply Mem;auto;lia.
- destruct(Ycgg input ctxt s0 k sys s t op bs pl tx msg fence first _ log
D M Root Site Ar Fetch Run Digits KeyFloor PL Key(proj1 I)Pl)as(_ & Keys & _ & _ & Mem).
refine(YebW head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H L Bound Safe _;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;apply Mem;auto;lia.
- destruct(YeEC input ctxt s0 k sys head s t lower(w2n op)h bs pl rows n bo arr tx log buf address msg fence first lo
D M U P Root Path At Time Fund Ptr Max Pl MemOp Fetch Run)as(_ & Keys & _ & _ & Mem).
refine(YebW head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H L Bound _ _;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;apply Mem;lia.
Qed.

Definition Yfs5 {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf :=
let I:=band_state head bs tx msg fence first owns tab log buf in
(forall mid fin,reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
Ya mid(strlit "done")(n2w 1) ->evaluate(Ybv,mid)=(None,fin) ->
Yl y=Yl fin ->I mid ->I fin) /\
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
reached YU(dec_clock x)Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YcIg(w2w op) ->List.In(w2n op)Yfi ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->I a ->I u).

Theorem Yfs4 input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
Yho start pl ->YKG start pl ->w2n pl+64<=w2n bs ->w2n YF<=w2n bs ->
Yce x ->Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
Yfs5 head x y bs tx msg fence first owns tab log buf ->
YfsM head x y bs tx msg fence first owns tab log buf.
Proof.
intros D start main M U P Root Path At Time Fund Digits KeyFloor PL Sp Pl Seed Key Hi End Pfx K(Fin & Disp).
split;[exact Fin|].
intros pc u op a Site Fetch Unpriced NotArith Call E Ia.
assert(Fa:Yut start head a lower bs pl rows n bo arr tx log buf address msg fence first lo)by exact Fund.
destruct(classic(YebU a op))as[Kind|Other].
- assert(Pa:Yce a).
{ destruct Pl as(ev & rec & Fr & Low & Gap & St);exists ev,rec;exact(conj Fr(conj Low(conj Gap St))). }
exact(YhGu input ctxt s0 k sys head a u lower op bs pl rows n bo arr tx log buf address msg fence first lo owns tab
D M U P Root Path(Yn _ _ _ _ _ _ At Site)Time Fa Digits KeyFloor PL Sp Pa Seed Key Hi End Pfx K Kind Fetch Call Ia).
- unfold YebU in Other.
assert(Case:YGH(w2n op))by exact(Yabd a op ltac:(tauto)ltac:(tauto)ltac:(tauto)Unpriced).
destruct(YaCs a(w2n op)ltac:(tauto)Case)as[W|(_ & Bad)].
+ exact(Disp pc u op Site Fetch Unpriced NotArith W Call E Ia).
+ destruct(YarM start head a lower bs pl rows n bo arr tx log buf address msg fence first lo Fa)as(_ & _ & Safe).
contradiction(Safe _ Bad).
Qed.
End QcKt.

Module QdCS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qkh QcsR QTB Qas QY QT QX0 QU QJ7 Qqa Qp7 QZ QaD Qge Qj8 QQ Qgr Qab Qbn QJ Qac QbW Q81 Qbls QaJQ Qie Qim QazE QmP QaR QN Qaq Qar QG Qaz QaO Qad QeE Qcd Qae.
Import Qaa3 QaWZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QalQ QNj QaG QFW.
 
Lemma Ygeo {F}(s t:state 64 F)hp tab key rv r(base limit:word 64):
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
88<=w2n base ->w2n base+24<=w2n limit ->w2n limit<=w2n hp ->w2n limit<=w2n tab ->
Yv r=tab ->YaM s hp r ->YV5 hp r key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/
(exists value,Ya s(strlit "value")value /\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->
forall a,w2n base<=w2n a ->w2n a+8<=w2n limit ->memory t a=memory s a.
Proof.
intros M H Al Hi Low Bt Bound Order A R Key T K Run.
set(X:=fun b len=>b=base /\len=w2n limit-w2n base).
assert(G:YcS s hp X[r]).
{ split.
- intros q[<-|[]];split;[exact(proj1 R)|].
intros b len c n[-> ->]Seg;pose proof(Ytj s hp r c n(proj1 R)Seg)as Le;rewrite A in Le.
unfold YS;lia.
- intros q u[<-|[]] [<-|[]]Ne;contradiction. }
assert(ND:List.NoDup(map Yv[r]))by(constructor;[simpl;tauto|constructor]).
destruct(Yf39 s t hp X[r]tab key rv r M H Al Hi G ND ltac:(intros b n[-> ->];lia)
(or_introl A)A R Key T K Run)as(_ & _ & _ & _ & _ & _ & _ & Keep & _).
intros a L U;apply(Keep base(w2n limit-w2n base)a(conj eq_refl eq_refl));unfold YA;lia.
Qed.

Theorem YlCe {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->Ybs s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value /\reached QG.entry_call start(Yh guestFn_jset)s /\
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yh guestFn_jdel)s /\
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
88<=w2n bs ->w2n tx<=w2n tab ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx ->
~(w2n log<=w2n x<w2n log+YH) ->memory t x=memory s x.
Proof.
intros Ms Facts Before After Slot T K Cases Low Floor x X Lo Away.
destruct Facts as(prior & (rn & N & _ & D & _ & R & O & _) & _).
set(owns:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YH)by(left;left;unfold Ybp;right;right;right;left;right;split;reflexivity).
assert(Buf:owns(YE bs)64)by(left;left;unfold Ybp;right;right;right;left;left;left;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & MF & FH & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YCk QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(Ya0W s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
pose proof(Yddd en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)as Un.
pose proof(proj2(Yfgq en tab _ next r Un Hen A(proj1 Tr)))as Reg.
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin).
refine(eq_trans _(Jf x ltac:(left;lia)Away)).
exact(Ygeo en fin next tab _ rv r bs tx(path_mapped _ _ _ _ Ms AtE)
Hen Aln(proj2 Span)Low ltac:(lia)ltac:(lia)Floor A Tr Reg Te Ke(or_intror(ex_intro _ value(conj Ve Ev)))x X Lo).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YaDN QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ injection Same as Mem Glob.
now rewrite Mem.
+ destruct(Ya0W s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
pose proof(Yddd en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)as Un.
pose proof(proj2(Yfgq en tab _ next r Un Hen A(proj1 Tr)))as Reg.
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin).
refine(eq_trans _(Jf x ltac:(left;lia)Away)).
exact(Ygeo en fin next tab _ rv r bs tx(path_mapped _ _ _ _ Ms AtE)
Hen Aln(proj2 Span)Low ltac:(lia)ltac:(lia)Floor A Tr Reg Te Ke(or_introl Ev)x X Lo).
Qed.
End QdCS.

Module QdCT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qkh Qaa3 QCE QaWZ QbC5 Qas QU QGT Qt5 Qp7 Qij QaD QQ Qh7 Qaf Qao Qbwu QJ QN QG Qaz Qav Qaeo.
Import Qb4h.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.


Import QY QdCS.
Theorem YhjQ {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=Yaib::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya u(strlit "k")(YE bs) ->
Ybs u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
88<=w2n bs ->(forall tab,Yj u tx 64=Word tab ->w2n tx<=w2n tab) ->
forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx ->~(w2n log<=w2n x<w2n log+YH) ->memory t x=memory u x.
Proof.
intros args site builder M At Kind Before After Key Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(YaB0 u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(Ybl6 u f Yaib rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(YcK u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.

intros Low Floor x X Lo Away.
refine(YlCe start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _ Low(Floor tab Slot)x X Lo Away).
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qh7.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawp)as ->.
destruct(YaYE false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawn)as ->.
right;exact(conj Visit Body).
Qed.
End QdCT.

Module QdCU.
Import Qbpl QbSY QcGe QaJM Qas QbC Qbn.
Import QaA.
Import Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbL Qbe QaB QCE QaGd Qa6V QaQ8 QbC5 QdP QY QT QU Qro Qdl Qqa Qp7 QZ QlZ QxD Qij QaD QQ Qa6 Qat Qab QDh Qh7 QJ Qac Qaa QN Qa3 QG Qaz Qby QDy Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.

Import QdCT.
Theorem YlCp {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start Yzj e ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->
(forall tab,Yj e tx 64=Word tab ->w2n tx<=w2n tab) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(Yzj,e)=(Some(panSem.Return ret),t) ->
88<=w2n bs ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx ->
~(w2n log<=w2n x<w2n log+YH) ->
(w2n x+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n x) ->memory t x=memory e x.
Proof.
intros builder P M0 At(Early & _)KeyGap After Sk Floor So Rows Run BsLow x X Lo Away GapX.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Low:88<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite YD0 in Hi;lia).
cbn[Yzj Yh guestFn_set_transient_storage body]in Run.
destruct(YvS Yzj e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YatL)as ->.
destruct(Yjn(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1 & W1).
pose proof(YD8(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(YvS _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(YcV _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(YbP 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDo e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite Yq by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,Yj x2 tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab S;apply Floor;unfold Yj in *;rewrite W in S by(right;lia);exact S. }
change(memory t2 x=memory e x).
destruct(YaLE _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(eq_trans _(W x GapX)).
exact(YhjQ start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey BsLow F2 x X Lo Away).
- pose proof(YcV _ _ _ _ C Ln)as C2.
destruct(YvS _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(YdY _ _ _ _ _ _ _ _ Yet D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(YdK(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(YaB(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y6N _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Yni in D.
injection D as <-;injection E as <-;apply YaaM;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yaa h(n2w 32)));lia. }
set(stop:=Yaa h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(Yv0 x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,Yaa;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
change(memory t4 x=memory e x).
assert(F5:forall tab,Yj x5 tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab S;apply F2;unfold Yj in *;rewrite Keep in S by lia;exact S. }
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(eq_trans _(eq_trans(Keep x ltac:(lia))(W x GapX))).
exact(YhjQ start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest BsLow F5 x X Lo Away).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QdCU.

Module QdCV.
Import QaA QbC Qb5.
Import Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qh9 Qd6 Qbe Qa9B Qxu QPb QCE Qaqw Qbww QaGx QaWQ QaQ7 QY QT Qa2 Qy3 Qp7 QZ QbF Qap QFC QaE Qij QaD QaV Qnf QQ Qa6 QEi QeV Qab Qd7 Qh7 Qcf QJ Qag Qis QaS5 Qaa QN QtW Qa3 QG QBl Qaz Qby Qad Qae.
Import QaVh Qbpl QaJM QbM Qni Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa9C QdCU Qaxx Qad7 Qas.
Theorem YlDA {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf0 msg fence first lo L ev rec kb r outer:
let builder:=BuilderKeyBuffer buf0 in
let Guard:=fun a=>YabS bs pl rows n bo arr tx log builder fence first kb a \/Yb7d bs outer log buf0 a in
let Q:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n tx<=w2n tab) ->
Yfs h bs outer ->w2n buf0<=w2n tx ->
Ya0 h ev rec ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
Q t /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h t /\(forall a,Guard a ->memory t a=memory h a) /\Ya0 t ev rec.
Proof.
intros builder Guard Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor(_ & _ & Bt & Tk)EndBuf Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YA tx 72(tx+n2w 64)%w)by(unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Guard a ->w2n a+8<=scratchStart)
by(intros a G;change(w2n hp<=scratchStart)in Max;destruct G as[(_ & _ & _ & b & len & Rg & Cell)|W];
[pose proof(Bnd b len Rg);unfold YA in Cell;lia|destruct W as[H|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia]).
set(P:=fun x=>Q x /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x /\(forall a,Guard a ->memory x a=memory h a) /\Ya0 x ev rec).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx & PairX & Slot & Current).
split;[|split].
2:{ refine(Yap7 h x y bs pl rows n bo arr tx log builder msg fence first PairX(YbUl x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));
intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(YhF x y ev rec E Current)]. }
refine(Yx7 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(YZa(Yh guestFn_op_tstore)h P Move YJD _ M tstore_checked r t
(conj Rows(conj(YbCK h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(YCm _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(Yap7 h x z bs pl rows n bo arr tx log builder msg fence first PairX(YbUl x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(Ybw _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YAd f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(Yv0 x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs & A & Lk & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbP 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(Yaae x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ refine(Yap7 h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;unfold builder in Eq;injection Eq as <-.
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(YbUj x z bs pl rows n bo arr tx log buf0 cell dir msg fence first lower owns kb 32
(path_mapped _ _ _ _ M(Yac _ _ _ _ At))Pair RM ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_introl Kgap)_ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold Ybp;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+ split.
* intros i Hi;rewrite <-(Slot i Hi);apply Words;destruct Hi as[(A & _)|W];[exact A|].
right;destruct W as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
* apply(Ybl7 x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YaEO h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(YcV _ _ _ _(proj1 M)At)as C.
pose proof(Ybl7 x z ev rec Fr Current(YaeK x z args b ls rt o C En Body)
(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:Yeu(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(QtW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YayD)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
pose proof(reached_child _ _ _ _ _ _ Hit(Qh7.call_child _ _ _ _ _ _ _ Here En))as Reached.
assert(FloorEn:forall tab,Yj en tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab F0;apply Floor;exact(eq_trans(eq_sym(Slot(tx+n2w 64)%w(or_introl(YbaE bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr)))))F0). }
pose proof(YcK x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)as RowsEn.
destruct(YbAo start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 Reached Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>N.le_trans _ _ _ After(FloorEn tab F0))So RowsEn Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ exact(Yap7 h x z bs pl rows n bo arr tx log builder msg fence first PairX(Yap7 x en z bs pl rows n bo arr tx log builder msg fence first(YbCK x en bs pl rows n bo arr tx log builder msg fence first eq_refl)PairEn)).
+ split;[|exact End].
intros i Hi;rewrite <-(Slot i Hi).
destruct Hi as[(_ & KeyAway & Away & b0 & len & Rg & Cell)|Band].
* exact(Keep b0 len i Rg Cell Away KeyAway).
* apply(YlCp start en z bs pl rows n bo arr tx floor log kbuf address buf0 msg fence first lo L ret
M0 Reached Order KeyGap After ltac:(rewrite G;exact Sk)FloorEn So RowsEn Body ltac:(lia)).
all: destruct Band as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QdCV.

Module QdCW.
Import Qac.
Import Qaz.
Import QlT.
Import Qaq.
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
Import QaGY QCE Qa9C QY QT Qah QR6 QQH QFB QaDp QaBA Qy3 QEK QuV Qp7 QaK QZ Qap Qawa QuH QaD QacC QQ Qbp Qab Qai QcO Qcf Qaf Qc1 QJ Qag Qaa Q6C QN QG QaO Qeu QaE1.
Import QaVh Qbww.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.



Import QdCV Qad7 Qaxx Qas.
Theorem YlDC input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower floor kbuf address lo items outer:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya0 s ev rec ->
(forall tab,Yj s tx 64=Word tab ->w2n tx<=w2n tab) ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
Yfs s bs outer ->w2n buf<=w2n tx ->YnR s t bs outer log buf.
Proof.
intros builder D start main M Base Sys Path Time U P After Fr Gap Lim Live Floor Rows Fetch Run Seed EndBuf.
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(Ybaa input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YJf input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Q:=fun y:state 64 HostMemory.HostMemory=>YnR s y bs outer log buf).
assert(KeepTx:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame LowWords Old i Offset;rewrite LowWords;[exact(Old i Offset)|].
destruct Seed as(_ & _ & Bt & Tk);change(w2n hp<=scratchStart)in Top.
destruct Offset as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Result:Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q t /\Ya0 t ev rec).
2:{ exact(proj1(proj2 Result)). }
refine(Y6d Q KeepTx main sys s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcK s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhF s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n tx<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(SeedH:Yfs h bs outer)by(change(Yfs(Yl h)bs outer);rewrite Eq;exact Seed).
destruct(YlDA start h y bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo items ev rec kb r outer
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F SeedH EndBuf Stack H Body Good)
as(Ry & Py & Fields & St).
split;[exact Ry|split;[|exact St]].
intros i Offset;exact(eq_trans(Fields i(or_intror Offset)) (f_equal(fun m=>m i) (f_equal(@memory 64 _)Eq:memory h=memory s))).
Qed.
End QdCW.

Module QdCX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbpB Qkh QbwD QcH QGw Q2Q QDj Qaht QbpG QauF QaIM Qf3 Qbii Q1H QaeS QhR QEj Qazo Qpx Qart Qbzy Qa8v QbrD Q4v Qbue QbzN Qa4o QbrE Qbnu QblL QaBZ Qbnv QbrC QanK QbpE Qbud Qbrs QbwP Qvg Q8y QaQy QbwX QdA Qas QY QT Qau QR6 Qel Qgw Qjf QeJ Qan QcK QaK QZ Qa1 Qca QaE Qaj QuH QaD Qpb QhE Qp1 QQ Qbp QqM Qab Qai QJ Qac Qaa QN QG Qaz Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Import QatB QfR QdCW QaLo Qaxx Qad7 QaO Qa1e.
Theorem YhGG input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head owns outer:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YdU s ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock sys ->w2n log+YH<=w2n tx ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
Yfs head bs outer ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first owns outer log buf s ->
band_state head bs tx msg fence first owns outer log buf t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad guestAst _ s0 D)as Base.
assert(Align:YhM s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->
Ydo s t ev rec /\YeG s t bs tx msg fence first /\Yj t rec i=Yj s rec i).
{ intros i Choice;destruct(Yzf ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YQ5 ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ycae input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand
(YIO s ev rec a _ Slot(conj Live eq_refl))). }
intros Seed EndBuf(Group & OldFrame).
destruct(Watch 72(or_introl eq_refl))as(_ & Regions & _).
destruct(Regions _ Group)as(more & New & Sub).
split;[exact(Yd8 t bs tx msg fence first _ more New Sub)|].
destruct Layout as(ws & item & items & _ & _ & _ & _ & _ & _ & Rows).
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
exact(YGc head s t bs outer log buf OldFrame
(YlDC input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower first(n2w 0)address lo items outer
D M Base Root Site Cut U P After Fr Gap Lo St Floor Rows Fetch Call
(YxV head s bs outer log buf Seed OldFrame)EndBuf)).
Qed.
End QdCX.

Module QbHf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQB QaYQ QcvH QatB Qa6Y QaSC QaDT QcvB Qj2 Qad7 Qho QCm QjJ Qcah Qbb Qcq QY QT QU Qan QaK QZ Qa1 Qca QQ QaQ Qa6 Qai QcO QJ Qac Qni Qaa QN Qih QG Qaz QaO Qad Qahp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import SourceSemantics.

Import BBCopy QbpB Qkh QbwD QcH QGw Q2Q QDj Qaht QbpG QauF QaIM Qf3 Qbii Q1H QaeS QhR QEj Qazo Qpx Qart Qbzy Qa8v QbrD Q4v Qbue QbzN Qa4o QbrE Qbnu QblL QaBZ Qbnv QbrC QanK QbpE Qbud Qbrs QbwP Qvg Q8y QaQy QbwX QdA Qas QY QT Qau QR6 Qel Qgw Qjf QeJ Qan QcK QaK QZ Qa1 Qca QaE Qaj QuH QaD Qpb QhE Qp1 QQ Qbp QqM Qab Qai QJ Qac Qaa QN QG Qaz Qeu.

Import QcKt QdCX QaN.
Import ListNotations.
Definition Yafa(done:list N) {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf :=
let I:=band_state head bs tx msg fence first owns tab log buf in
(forall mid fin,reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
Ya mid(strlit "done")(n2w 1) ->evaluate(Ybv,mid)=(None,fin) ->
Yl y=Yl fin ->I mid ->I fin) /\
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
reached YU(dec_clock x)Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YcIg(w2w op) ->List.In(w2n op)Yfi ->~List.In(w2n op)done ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->I a ->I u).


Theorem Yfs3 input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo owns tab kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock sys ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbT x tx ->FLOOKUP(globals x)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
Yln x ->Yfs head bs tab ->w2n buf<=w2n tx ->
Yafa[93]head x y bs tx msg fence first owns tab log buf ->
Yfs5 head x y bs tx msg fence first owns tab log buf.
Proof.
intros D start main Sys At U P Cut Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Seed EndBuf(Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Call End Ia.
destruct(N.eq_dec(w2n op)93)as[Hit|Other].
2:{ exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn;intuition)Call End Ia). }
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(YaH _ _ _ _ Site)as H;change(clock en<=clock x-1)in H;lia).
refine(YhGG input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head owns tab
D(proj1(YpZ x en Fuel Eq))Sys(Yn _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Eq Live)
Fetch Call Seed EndBuf Ia).
- change(YbT(Yl en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals x);exact Key.
Qed.
End QbHf.

Module Qc4L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdV QaA Qf8 Qbe QaB Qkh QT QX0 QU Qbd QaBE Qdl Qbg QLH QaD QrT QQ QcQ Qat Qv3 QOR Qab QbD Qag Q1r QWI QaG QaR QN Qaz QaO Qad Qam QaT Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Import QdV Qtj Qa9x QaUw Qbh6 Qpa QaV5 QY QU QrT QQ Qac QN Qar QaO Qad Qcd.

Import QcvG QaLo Qa1e Qad7 Qaxx QDM QfR QatB QgA Qaq QZ.
Lemma Yh5o {F}(s t:state 64 F)bs tx msg fence first key(O:word 64->N->Prop)outer log buf:
mapped s ->YZ s bs tx msg fence first O ->YfC s tx key ->Ya s(strlit "k")key ->
evaluate(YdR 40 "k",s)=(None,t) ->
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(YE bs)(Yc5(YE bs)(YBB buf)) ->
Yfs s bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->
YnR s t bs outer log buf.
Proof.
intros M Before(h & item & P & Slot & Tr & Width & Bound)K Run.
pose proof Before as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & _ & Ts & _).
assert(h=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst h.
set(tab:=Yv item)in *.
assert(Target:mark_key s tab key).
{ exists hp,item;split;[exact H|split;[reflexivity|split;[exact Tr|]]].
apply(Ya7R true s hp item key Tr A).
left;rewrite Width;fold tab;lia. }
destruct(YkP s t 40 "k" tx tab key(proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 40=Word tab)by(change(Yj(Yl en)tx 40=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & Ptr & R & Row & Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(YhL s en h r Entry Row)Q)). }
intros B Tx Msg Band Seed Gap EndBuf.
assert(Se:Yfs en bs outer)by(change(Yfs(Yl en)bs outer);rewrite Entry;exact Seed).
destruct(YdFH en fin bs tx msg fence first tab key(n2w 1)ret outer O B Tx Msg Me
(YgR s en bs tx msg fence first O Entry Before)
(or_intror(ex_intro _(Build_record_table 40 52 56 8)(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))(conj(or_intror(or_intror(or_introl eq_refl)))SlotE)))) (YaaE en O _ key TargetE)T Key V Body Se)as(Keep & Root).
destruct Seed as(_ & _ & Bt & Tk).
intros x A0;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin),<-(f_equal(@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold YA,Yc5;rewrite YaTo by lia;lia.
- apply(Keep _ _ _ B);unfold YA;rewrite Yq by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
Theorem Yf3g {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret head region outer stop:
let buf:=YE bs in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
Yfs head bs outer ->w2n log<=w2n stop ->w2n stop<=w2n tx ->
band_state head bs tx msg fence first region outer log stop s ->
band_state head bs tx msg fence first region outer log stop t.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run Seed EndLog Stop(Rt & Old).
split.
{ destruct(Yewf s t bs pl rows n bo arr tx log builder msg fence first ret Prefix Cache Lo Hi After M Buf Run _ Rt)as(more & Final & Sub).
exact(Yd8 t bs tx msg fence first _ more Final Sub). }
apply(YGc head s t bs outer log stop Old).
set(owns:=band_owns region bs stop)in *.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yp6 s bs tx msg fence first owns _ Rt Prefix).

assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
intros x _;exact(f_equal(fun m=>m x)(f_equal fst Data)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSi s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:YfC en tx buf)by(apply(Yxr s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around).
pose proof(YaI1 entry z bs tx msg fence first O
(YgR en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfC entry tx buf)by(exact(Yxr en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YaCc entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfC u tx buf)by(exact(Yxr z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
assert(S0:Yfs s bs outer)by exact(YxV head s bs outer log stop Seed Old).
assert(Band:YnR s u bs outer log stop).
{ intros a0 W;change(memory z a0=memory s a0);rewrite(Around a0).
- exact(f_equal(fun m=>m a0)(f_equal fst Before)).
- destruct S0 as(_ & _ & Bt & Tk);fold buf in Tk.
destruct W as[In|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
pose proof(Yh5o u mid bs tx msg fence first buf O outer log stop Mu
(YgR z u _ _ _ _ _ _ eq_refl Ck)Cu Key Write BsR TxR MsgR
(or_introl(or_intror(conj eq_refl eq_refl))) (YxV s u bs outer log stop S0 Band)Hi EndLog)as Bmid.
intros a0 W;rewrite(f_equal fst All:memory t=memory mid);exact(eq_trans(Bmid a0 W)(Band a0 W)).
Qed.
End Qc4L.
