From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0018 ProofBatch0007 ProofBatch0047 ProofBatch0054 ProofBatch0030 ProofBatch0009 ProofBatch0004 ProofBatch0019 ProofBatch0016 ProofBatch0014 ProofBatch0005 ProofBatch0055 ProofBatch0013 ProofBatch0015 ProofBatch0056 ProofBatch0023 ProofBatch0027 ProofBatch0003 ProofBatch0006 ProofBatch0036 ProofBatch0057 ProofBatch0024 ProofBatch0011 ProofBatch0037 ProofBatch0067 ProofBatch0084 ProofBatch0086 ProofBatch0094 ProofBatch0035 ProofBatch0045 ProofBatch0001 ProofBatch0063 ProofBatch0062 ProofBatch0066 ProofBatch0042 ProofBatch0131 ProofBatch0120 ProofBatch0129 ProofBatch0132 ProofBatch0076 ProofBatch0043 ProofBatch0134 ProofBatch0133 ProofBatch0065 ProofBatch0080 ProofBatch0078 ProofBatch0118 ProofBatch0053 ProofBatch0127 ProofBatch0077 ProofBatch0075 ProofBatch0083 ProofBatch0130 ProofBatch0099 ProofBatch0103 ProofBatch0073 ProofBatch0074 ProofBatch0070 ProofBatch0068 ProofBatch0046 ProofBatch0044 ProofBatch0051 ProofBatch0079 ProofBatch0069 ProofBatch0095 ProofBatch0110 ProofBatch0124 ProofBatch0096 ProofBatch0058 ProofBatch0082 ProofBatch0089 ProofBatch0059 ProofBatch0091 ProofBatch0092 ProofBatch0121 ProofBatch0085 ProofBatch0081 ProofBatch0020 ProofBatch0100 ProofBatch0122 ProofBatch0090 ProofBatch0123 ProofBatch0126 ProofBatch0125 ProofBatch0128 ProofBatch0114 ProofBatch0026 ProofBatch0088 ProofBatch0087 ProofBatch0093 ProofBatch0064 ProofBatch0098 ProofBatch0072 ProofBatch0071 ProofBatch0052 ProofBatch0116 ProofBatch0104 ProofBatch0107 ProofBatch0097 ProofBatch0012 ProofBatch0106 ProofBatch0109 ProofBatch0038 ProofBatch0028 ProofBatch0034 ProofBatch0060 ProofBatch0039 ProofBatch0041 ProofBatch0061 ProofBatch0033 ProofBatch0008 ProofBatch0105 ProofBatch0101 ProofBatch0117.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list extra.
From Galette.HOL.src.coretypes Require option.
From InitE Require Parameters.

Module QbP0.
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

Example checked_stack_ws:forallb(preserves_key(strlit "ws")7)Y01=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YdYR {F} stmt(s t:state 64 F)fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->YaU r ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B K;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact K. }
refine(YtX stmt s P Transport _(Yoq stmt s P Transport YcE _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
intros site f args Check Here x p ls rt o z Visit Kx Enter Body Good.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(Ybw(strlit "ws")7 f((proj1(forallb_forall _ _))checked_stack_ws f(YAd f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Kx).
Qed.
End QbP0.

Module Qcmg.
Import QaG Qig.
Import Qag QdO QbM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY Qkh Qaa3 QYm QavQ QPb Qasz Qas QeL QU Qke Qm7 Qau Qan QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai Qcf QJ QeR Qac QafT Qbcw Qaa QaR QN QkW QG QBl Qvr Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.
Import QbP0 Qa3q QbHS Qaa7 QrF Qbsj Qcn Qah Qb9 Qov.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\Ya0 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma cache_frame s t:Yl t=Yl s ->Ready s ->Ready t.
Proof.
intros Same(A & C);split.
- exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same A).
- exact(live_child_frame initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t Same C).
Qed.

Lemma cache_stack stmt s t fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->
evaluate(stmt,s)=(r,t) ->YaU r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow(Init & C);split.
- exact(YbBK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room stmt s t fuel r Static M Fr Run Flow Init).
- destruct(Ysx stmt s t ev rec fuel r Static M Fr(proj2 Init)Run Flow)as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B
(YdYR stmt s t fuel r Static M Run Flow)_ C).
split;[intros i I;apply Keys;apply in_or_app;now right|exact W].
Qed.

Lemma cache_operand s t:mapped s ->Yk5 s t ->Ya0 t ev rec ->Ready s ->Ready t.
Proof.
intros M Op St(R & C);split.
- exact(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t M Op St R).
- destruct Op as(K & D & B & W).
pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B _ _ C).
+ now rewrite K.
+ split;[intros;now rewrite K|exact W].
Qed.

Theorem cache_account_tail input ctxt s0 k fb T chg(ext:bool)h t r lower root stack tail l(builder:Qas.builder_region)a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YON ext)(Yv6 ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
(Yd9(effect_function YcE 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->

(forall en z v aa ak,
reached fb h(Yz7 ext)en ->reached QG.entry_call start(Yz7 ext)en ->lower<=clock z ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yz7 ext,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z) ->
Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YaiL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Final & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(cache_operand h t Ms Done(proj1(proj1(proj2(proj2 Final))))Init)|apply(cache_frame l1 t F1)].
pose proof(cache_operand h u1 Ms Keep1(proj1(proj1(proj2(proj2 B1))))Init)as Rows1.
destruct(YaFw _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(cache_frame l2 l1 F2).
pose proof(cache_operand u1 u2 M1 Keep2(proj1(proj1(proj2(proj2 B2))))Rows1)as Rows2.
destruct(YauC _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Final & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(cache_operand u2 l2 M2 Done(proj1(proj1(proj2(proj2 Final))))Rows2)|apply(cache_frame l3 l2 F3)].
pose proof(cache_operand u2 u3 M2 Keep3(proj1(proj1(proj2(proj2 B3))))Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(cache_stack chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(cache_stack chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "c")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
assert(Rows5:Ready u5).
{ pose proof(Ycyw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c(strlit "c")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1(proj1 Rows4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(YbH5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 Rows4)as(Reg & Cold & Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(Yao _ _(proj1 ws_pointer_after_init)(YxC,u4)(proj1 M4)eq_refl _ _ E5)
(fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O)_ Cold Cache).
intros world _(Front & _)addr Lo Hi.
assert(Base:Yak u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88)addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yv6 ext)=Some([(strlit "addr",One)],(Yz7 ext,YON ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(Yv6 ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yhw(Yv6 ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cache_frame last l3 Ft).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qaa.Yn _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia)Ben Kaddr Body(cache_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(cache_stack T u6 last 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Tail Lf
(cache_frame z u6 eq_refl HZ)).
Qed.
End Account.
End Qcmg.

Module Qcmh.
Import Qaf.
Import Qaq QakR QfN QfW Qad.
Import HostMemory.
Import Qa9y QZ QY.
Import Qae QccL QbZs.
Import Qu5.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QajF QaA Qas QT QU QafO QbC Qan Qaj QaV QQ Q9P Qab Qai Qdp Qao QJ Qub QbnZ QY4 QcU QhK Qaa QaR QN QG Qbo QdZ QcC.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.
Import Q8O QavA.
Section ReadLinks.
Variable deploy:prog 64.

Theorem YjU9(Choice:YTd deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key(watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->
(forall(call:state 64 HostMemory.HostMemory)dst,YZ call bs tx msg fence first owns ->Yau call ->
(Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Y6k call dst key) ->
(forall a,watch a ->w2n YF<=w2n a /\Ya9 start a) ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yau en ->Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau mid /\
(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Bounds Cover Before Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(conj(proj1 result)(proj2(proj2 result))))(YeWy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Included _ _(or_intror(conj eq_refl eq_refl)))Before
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QavA.pre_getter_checked])Yau mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(YaJh s t bs tx msg fence first h top owns h 0(proj1 Reg)H T
(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z -> Site Args Enter call Body Flow Cut Reg Q.
destruct(YgiY deploy Choice en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve
site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L & R & Kept).
split;[exact L|split;[exact R|]].
intros a A;destruct(Cover a A)as(b & len & O & Fit);exact(Kept b len a O Fit).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(YYS input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
exact(Yc1C child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(YYS input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
+ exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Align & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Bounds a W)as(L & Order).
destruct(YYS input ctxt s0 k _ en child x a D Origin At Order)as(nib2 & Key2 & Gap2).
rewrite Bound in Key2;injection Key2 as <-.
destruct(Cover a W)as(b & size & O & (Lo & Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet(w2n stop-w2n packet)ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
* apply(YjH x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
* apply(YC4 x z a v C);[|exact Ev].
apply(YDn input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End ReadLinks.
End Qcmh.

Module Qcw6.
Import QbPY QbPZ QaFX Qig.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qas QX0 QdI Qau QbC Qan Qaj QQ Qai Qdp QJ QMf QbdK Qa7t Qu5 QN QG Qaz QdZ.
Import QX1 Qah3 QaaF QaNC QaR6 QcU QaR Qaq QU Qb9 Qh5.
Import QT QcC.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.


Import QbHS Qa8L QrF QagA Qig Qcn Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import Qcmh Qcc2 QYy Qbl9 QeD QfR Qhk QafT QakC.
Theorem YdJd input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->
evaluate((Yh guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->

Ya en(strlit "addr")key ->w2n(YE bs)+59<=w2n tx ->Ycv bs tx msg fence first en key ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yau en ->Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau mid /\
(forall world,Yba start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links.
set(watch:=fun a:word 64=>exists world,Yba start world /\w2n world<=w2n a /\w2n a+8<=w2n bs).
assert(Bounds:forall a,watch a ->w2n YF<=w2n a /\Ya9 start a).
{ intros a(world & (Front & _ & _ & nib & K & Bound) & Lo & Hi).
split;[lia|intros q Q;rewrite K in Q;injection Q as <-;lia]. }
assert(Cover:forall a,watch a ->exists b len,owns b len /\YA b len a).
{ intros a(world & (Front & _) & Lo & Hi).
exists(n2w 88),(w2n bs+80-88);split;[apply Included;left;left;left;right;right;right;right;right;auto|].
unfold YA;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
assert(Before:forall a,watch a ->w2n a+8<=w2n packet).
{ intros a(world & _ & _ & Hi).
destruct(proj1 Reg)as(h & o & f & w & _ & _ & _ & B & T & F & _);lia. }
destruct Query as[Sep|Created].
- destruct(YjU9 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key watch
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg
(fun call dst R L Slot=>Yc8Y call bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key
(Yd8 call bs tx msg fence first _ owns R(fun p len H=>Included p len(or_introl H)))L Gap Slot Sep)
Bounds Cover Before Reg Links)as(R & L & Keep).
split;[exact R|split;[exact L|intros world W a Lo Hi;apply Keep;exists world;auto]].
- destruct(YekF input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Created Reg Links)as(R & L).
split;[exact R|split;[exact L|]].
destruct Created as(Al & _ & X & RX & Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(YhY en bs tx msg fence first owns X(proj1 Reg)RX)as Both.
pose proof(YbpS en bs tx msg fence first key wide Both(or_intror Address)Al)as Held.
assert(C:forall a,watch a ->exists b len,wide b len /\YA b len a).
{ intros a W;destruct(Cover a W)as(b & l & O & Fit);exists b,l;exact(conj(or_introl O)Fit). }
intros world W a Lo Hi.
refine(proj2(YgvP _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val watch
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p l Q=>or_introl(Included p l Q))
(ex_intro _ key(conj Arg Held))Bounds C(conj Both(proj2 Reg)))a _).
exists world;auto.
Qed.
End Qcw6.

Module Qcc3.
Import Qaf.
Import Qcw6.
Import QbPY QbPZ QaFX Qig.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qas QX0 QdI Qau QbC Qan Qaj QQ Qai Qdp QJ QMf QbdK Qa7t Qu5 QN QG Qaz QdZ.
Import QX1 Qah3 QaaF QaNC QaR6 QcU QaR Qaq QU Qb9 Qh5.
Import QT QcC.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.


Import QbHS Qa8L QrF QagA Qig Qcn Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import Qcmh Qcc2 QYy Qbl9 QeD QfR Qhk QafT QakC.
Theorem ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->
evaluate((Yh guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->

Ya en(strlit "addr")key ->w2n(YE bs)+59<=w2n tx ->w2n bs<=w2n arr+128 ->Ycv bs tx msg fence first en key ->
YdG en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
Yau en ->G en ->Yau mid /\G mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Base Query Ix G Links(Reg & Cold & Cache).
destruct(YdJd input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links)as(R & L & Low).
split;[exact L|split;[exact R|]].
assert(Frame:Yb1 en mid bs tx msg fence first).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(YhY en bs tx msg fence first owns more(proj1 Reg)T)as Both.
destruct(YdJd input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p l Q=>or_introl(Included p l Q))Arg Gap Query
(conj Both(proj2 Reg))Links)as(Rw & _).
exact(Yd8 mid bs tx msg fence first more wide(proj1 Rw)(fun p l H=>or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as M.
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_get_account,en)M eq_refl _ _ Run)
Frame _(fun world _=>Low world)Cold Cache).
intros more T b len a O H(Lo & Hi).
pose proof(YvE bs tx msg fence first en key Query(proj2(proj2 Ix)))as Read.
refine(history_getter_tracked input ctxt s0 k en mid val lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Root U P Run Time ltac:(lia)key Read Arg Ix more T a _).
split;[lia|exists b,len;exact(conj O(conj Lo Hi))].
Qed.
End Qcc3.

Module Qc8i.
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
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.

Import Qbn2 QcMJ QaCS QdI QcU QcC.
Import Qht.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbH bs tx log bo arr floor.

Theorem YdJc(s t:state 64 F)rv:
let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+64<=w2n arr+128 ->G s ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->G t /\
forall p len a,owns p len ->YA p len a ->
(w2n a+8<=w2n bs \/w2n arr+128<=w2n a) ->memory t a=memory s a.
Proof.
intros key M Sk Early Inv Run.
assert(Sub:forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros;apply Cover;now left).
assert(Frame:forall u v:state 64 F,mapped u ->G u ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->G v).
{ intros u v Mu T Mem Gl D B;refine(YbNR u v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
Mu Gl D B _ Sub Early Bounds T);intros;now rewrite Mem. }
assert(Fit:w2n key+52<=dimword 64)by(destruct Bounds as(_ & _ & _ & E & _);pose proof(w2n_lt tx);lia).
destruct(Yaaq s t key rv M Sk Fit Run)
as[(Same & Dom & Byte)|(u & mid & At & K & Gl & D & B & Write & Mark & Final & Dom & Byte)].
- split;[exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte)|].
intros;now rewrite(f_equal fst Same:memory t=memory s).
- pose proof(YbNR s u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M Gl D B Write Sub Early Bounds Inv)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(YkP u mid 40 "k" tx(Yv q)key(proj1 Mu)Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yv q)).
{ change(Yj(Yl en)tx 40=Word(Yv q));rewrite Entry;exact(proj2 Slot). }

pose proof(Yd2C bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(YeOs en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Yv q)key(n2w 1)r owns spec
Cover Me(proj1 Ie)(proj2 Ie)Member ltac:(cbn;tauto)Bound Query Tab Key Val Ev)as(Done & Keep).
pose proof(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte)|].
intros p len a O Cell Outside.
rewrite(f_equal fst Final:memory t=memory mid),(f_equal memory Exit:memory mid=memory fin),
(Keep p len a O Cell),(f_equal memory Entry:memory en=memory u).
pose proof(proj1(proj1 Inv))as(hp & os0 & fs0 & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
pose proof(YlI bs ltac:(lia))as Above.
apply Write;unfold key in *;lia.
Qed.
End Lookup.
End Qc8i.

Module QdI4.
Import Qaf.
Import Qcw6.
Import QbPY QbPZ QaFX Qig.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qas QX0 QdI Qau QbC Qan Qaj QQ Qai Qdp QJ QMf QbdK Qa7t Qu5 QN QG Qaz QdZ.
Import QX1 Qah3 QaaF QaNC QaR6 QcU QaR Qaq QU Qb9 Qh5.
Import QT QcC.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.


Import QbHS Qa8L QrF QagA Qig Qcn Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import Qcmh Qcc2 QYy Qbl9 QeD QfR Qhk QafT QakC.

Import Qc8i.

Theorem ordinary_get_code_cache(start en mid:state 64 HostMemory.HostMemory)val bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
mapped en ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YE bs)) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
evaluate(Yh guestFn_get_code,en)=(Some(panSem.Return val),mid) ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
Yau en ->G en ->Yau mid /\G mid.
Proof.
intros M Sk Early Bounds Room Included Run G Links(Reg & Cold & Cache).
destruct(YdJc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Included Room Bounds en mid val M Sk Early(conj Reg Links)Run)as((R & L) & Low).
split;[exact L|split;[exact R|]].
assert(Both:forall more,YZ en bs tx msg fence first more ->
YZ mid bs tx msg fence first more /\
forall b len a,more b len ->YA b len a ->w2n arr+128<=w2n a ->memory mid a=memory en a).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(YhY en bs tx msg fence first owns more(proj1 Reg)T)as All.
destruct(YdJc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p l Q=>or_introl(Included p l Q))Room Bounds en mid val M Sk Early(conj(conj All(proj2 Reg))Links)Run)
as((Rw & _) & Keep).
split;[exact(Yd8 mid bs tx msg fence first more wide(proj1 Rw)(fun p l H=>or_intror H))|].
intros b len a O C H;exact(Keep b len a(or_intror O)C(or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_get_code,en) (proj1 M)eq_refl _ _ Run)
(fun more T=>proj1(Both more T))_ _ Cold Cache).
- intros more T b len a O Hi C;exact(proj2(Both more T)b len a O C(N.le_trans _ _ _ Hi(proj1 C))).
- intros world _(Front & _)a Lo Hi.
refine(Low(n2w 88)(w2n bs+80-88)a _ _(or_introl Hi)).
+ apply Included;left;left;left;right;right;right;right;right;auto.
+ unfold YA;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia.
Qed.
End QdI4.

Module Qc8j.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY Qaw7 QbeR Qb9 Qas QT QU Qape Qan Qaj QN1 QNr Qhk QrT QQ QbZ Qa6 Qab Qai QJ QeR QfY Qac QarY QbPQ QafT Qaa QaG QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import Qa5Z QbUg Qbn2 QaCS QdI QcU QcC Qu5 QbC QaA QdZ.
Import Qcc3 QdI4 QrF Qaa7 QgD QP7 QfR.
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbH bs tx log bo arr floor.

Theorem ordinary_external_cache input ctxt s0 k ex ef v lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n(YE bs)+64<=w2n arr+128 ->
Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
let Live:=fun x=>Yau x /\QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start x in
Live ex ->Live ef.
Proof.
intros D start(out & Init & Path)U P Time Nib Sp Pl Early Addr Hi Fit Run Live Gex.
assert(Move:forall s t,Yl t=Yl s ->Live s ->Live t).
{ intros s t E(L & C);exact(conj(Yb8 s t E L)
(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t E C)). }
pose proof(Qaa.Yn _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(YhH _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.

pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Move ex en eq_refl Gex)as Gen.
pose proof(Yu5 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Yd8 en bs tx msg fence first _ owns(proj1(proj1(proj2 Gen))) (fun p l Q=>Cover p l(or_introl Q))) (proj1 Gen)ltac:(lia))as Ix.
pose proof(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target
D U P Nib Sp Pl ltac:(lia)ltac:(lia)
(ex_intro _ out(conj Init(Qaa.Yn _ _ _ _ _ _ Path In)))
(Qaa.Yn _ _ _ _ _ _ At In)Body ltac:(lia)Room Cover eq_refl ltac:(lia)ltac:(lia) (or_introl(or_intror(conj Hi Fit)))Ix(proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(YhH _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.

pose proof(Move z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof(proj1(proj1(proj2 Ge2)))as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(ordinary_get_code_cache start en2 z2 v2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Me2 Sk Early Bounds Room Cover Body2(proj1 Ge2) (proj2 Ge2))as G2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }

apply(Move u2 last2 Final).
exact(Move z2 u2 eq_refl G2).
Qed.
End Lookup.
End Qc8j.

Module QdI5.
Import Qcf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY QavQ Q0R Qb3w Qasz QoH Qas QeL QY QU Qau Qcw QbQ Qaj Qm4 QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai QJ Qac QarY Qbcw Qbs Qaa QN QG Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import Qbsj.
Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.
Import Qcmg Qa3q QbHS QrF Qcn Qah Qb9 Qov QaG Qig Qbcw.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\Ya0 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Theorem ordinary_copy_charge input ctxt s0 k q h t r lower root stack tail l(builder:builder_region)a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\Ready t \/
Yy2(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\Yab u ev /\Y7 u /\
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\Ready u /\
Ya u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YbWA h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;exact(conj Done(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h t Ms H(proj1(proj1(proj2(proj2 Done))))Init)). }
pose proof(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h u3 Ms H3(proj1(proj1(proj2(proj2 B3))))Init)as W3.
assert(Ch:Yd9(effect_function YcE 2)Ye6=true /\
keeps_local(strlit "addr")Ye6=true /\keeps_local(strlit "acc")Ye6=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec l3 t F3
(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room Ye6 u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(YfT h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOQ h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye6 2 _ Cc M3 B3 E Lf). }
pose proof(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room Ye6 u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first Ye6 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(Yai5 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YFJ u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "acc")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
pose proof(proj2(Yr8 Ye6 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(YcW u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists YFJ,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite <-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
{ pose proof(Ycyw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c(strlit "acc")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1(proj1 W4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(YbH5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 W4)as(Reg & Cold & Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(Yao _ _(proj1 ws_pointer_after_init)(YFJ,u4)(proj1 M4)eq_refl _ _ E5)
(fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O)_ Cold Cache).
intros world _(Front & _)addr Lo Hi.
assert(Base:Yak u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88)addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
Qed.
End Account.
End QdI5.

Module QdI6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY Q0R Q7K Qbnr Qom QoH QeL QY QT Qon QhS Qbex QZ QbQ Qxp QaV QhE Qbr Qp1 QQ QbS Qer QjM Qv3 Qab Qao QJ Qbv Qag QarY QUk QN QkW QdO QG Qet Qad Qam Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import Qbsj Qcf Qew QbM.
Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.
Import Qcmg Qa3q QbHS QrF Qcn Qah Qb9 Qov QaG Qig Qbcw.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\Ya0 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma ordinary_copy_expand(start x t o:S)root stack tail l(builder:Qas.builder_region)a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args YcX ls rt ->
evaluate(YcX,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Ready x ->Ready t.
Proof.
intros site Cs Root M(N & (Xx & Res & Ox) & (_ & Links) & Handles)Bf Ba Enter Body.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).

assert(All:forall key,List.In key Yie ->FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(Yao(strlit "bal_accounts")YgW _(YcX,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
- refine(Yao(Yae false)YgW _(YcX,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
}
intros(W & C);split.
2:{ pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x t hp M Ptr Dom Be
(Yao _ _(proj1 ws_pointer_after_init)(YcX,u)(proj1 M)eq_refl _ _ Body)_ C).
split;[exact All|exact Low]. }
exact(YbTi bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be All Low(proj1 Sz)W).
Qed.
End Account.
End QdI6.

Module QdI7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY Q0R Q7K Qbnr Qom QoH QeL QY QT Qon QhS Qbex QZ QbQ Qxp QaV QhE Qbr Qp1 QQ QbS Qer QjM Qv3 Qab Qao QJ Qbv Qag QarY QUk QN QkW QdO QG Qet Qad Qam Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import HostMemory.
Import Qbsj Qcf QaVh Qis Qa3 Qd1 Qbv.
Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.
Import Qcmg Qa3q QbHS QrF Qcn Qah Qb9 Qov QaG Qig Qbcw.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let CacheLive:=QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\Ya0 s ev rec) /\CacheLive s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Context(h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Definition copy_end_ready(x:S):=
rj_inv h ev rec tail l bs tx msg fence first x /\Yab x ev /\Ready x.
Lemma ordinary_buffer_end(x z:S)args p ls rt r:
mapped x ->copy_end_ready x ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->copy_end_ready z.
Proof.
intros Mx(J & Buf & Cell)Span En Body Flow;pose proof(proj1 Mx)as Cy.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(YjP _(Yju 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(Yafh x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Buf as(fp & Fp & Base & Len & Cap).
destruct(YeK x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1(proj1(proj1 J)))as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yak8 x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(Yio x z ev _ _ Buf).
+ now rewrite G.
+ intros i I;unfold Yj;apply High;unfold Ymm in I.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room x z Mx
(conj G(conj D(conj B Low))) (proj1(proj1(proj1 Jz)))Cell).
Qed.

Lemma ordinary_copy_end(x z:S)r:
mapped x ->copy_end_ready x ->
(forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->
Yab u ev ->copy_span u ev args) ->
evaluate(YzS,x)=(r,z) ->Yaf r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H(I & Fp & K);pose proof(YSt h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(YSt h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(Yej s t ev E Fp)(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room s t Ms
(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun mem=>mem a) (f_equal fst E:memory t=memory s))))) (proj1(proj1(proj1 It)))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).

assert(Check:Yd9 Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u /\P u /\Yx y=Yx u /\memaddrs y=memaddrs u /\be y=be u).
assert(Shift:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0(w & Mw & Pw & Ew & Dw & Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u(w & Mw & Pw & Ew & Dw & Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcC copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I & Fp & K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(YP _ _ _ _ Body Mu)|split;[|auto]].
exact(ordinary_buffer_end u y args p ls rt o Mu
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->YaU r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(YtX copy_guard x Lift Shift Allow Calls M copy_guard Check x o t
(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl)))))E Flow). }
destruct(Ykt _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I & Buf & K).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yd9(effect_function YcE 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(YsC y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Yr8 copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.
End QdI7.

Module Qc8k.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjY Q0R QaVf QaTN Qa4j Qa5u Q7K QbGG Qas QY QT QU Qke Qm7 QhS QVG Qan QZ QbQ Qaj QaV QhE Qp1 Qj9 Qadp QQ QbZ Qa6 QbS Qab Qai Qao QJ Qag QarY Qcl3 Qcl4 QbPR QUk Qbs Qaa QN QG Qet Qaz Qam Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QcMQ QcMR QcMS Qcf Qas.
Import QccX QVG QdI Qa6 Qaz.
Import Qu5.
Import Qag QdO QbM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY Qkh Qaa3 QYm QavQ QPb Qasz Qas QeL QU Qke Qm7 Qau Qan QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai Qcf QJ QeR Qac QafT Qbcw Qaa QaR QN QkW QG QBl Qvr Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.

Import Qa5Z QTN QhJ Qa2 QaA QbC QdZ QhK Qan Qaj QT.
Import QccY Qbsj QaVi.
Import Qcmg Qc8j QrF QdI5 QdI6 QdI7.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\Ya0 s ev rec.



Theorem ordinary_copy_handler input ctxt s0 k lower h root stack tail l aa ak fb z0 r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->Yah bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Ygo start fb h ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->

fb=Yh guestFn_op_extcodecopy ->YdU h ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z0) ->Yaf r ->lower<=clock z0 ->
let G:=QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Ready h /\G h) ->Ready z0 /\G z0.
Proof.

intros D start U P Nib Sp Pl Bounds Order Early(out & Init & Path)Room Sub -> Copy Buf Bh Run Good Low G Rh.
pose proof(Qaa.Yn _ _ _ _ _ _ Init Path)as Root.
set(fb:=Yh guestFn_op_extcodecopy)in *.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Sponge:w2n YF<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).

destruct(ordinary_copy_charge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k YyH h z0 r lower root stack tail l builder aa ak
D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ exact(proj2 Done). }
unfold YyH in S,Rx.
destruct(Ykt _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(Y7v x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YGi x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(YcW x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(ordinary_copy_expand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
destruct(Y7u start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(YfT h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaL in *;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yej y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(YhH _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(FnCode:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(Yn _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(Yak7 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YaVi input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yago input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_ & Bz) & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Code:Yy2 fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }

pose proof(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec y en Frame WatchY)as WatchEn.
assert(O:Ygo start(Yh guestFn_ext_code_of)en).
{ exists out;exact(conj Init(Yn _ _ _ _ _ _ Path In)). }
pose proof(YcxR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub
CodeSite ltac:(lia)Ben Kaddr Body(proj1 WatchEn))as ReadyZ.
pose proof(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en z v lower _ D O U P ltac:(lia)Nib Sp Pl Early Kaddr Hi Fit Body
(conj(proj1(proj2(proj1(proj1 WatchEn))))(proj2 WatchEn)))as Gz.
pose proof(conj ReadyZ(proj2 Gz))as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YJ site(strlit "buffer_read")args ->
Yab w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y49 h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Copy h eq_refl
(Y6A h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }

destruct(ordinary_copy_end bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room h root stack tail l N u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(Yi0 z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz
(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec z u eq_refl WatchZ)))
Span Tail Good)as(_ & _ & Field).
exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec fin z0(eq_trans F Ft)Field).
Qed.
End Account.
End Qc8k.

Module QcM3.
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
Import QTS Qd6 Qbe Qa1V Qxu QaVh Qaqw QaGx QaWQ QY QT QU QlJ QeO Qel Qfq Qb8 QFB Qy3 QEK QaK QZ Qap QFC Qaj QuH QGB QaD QaV QhE Qnf Qazr QQ Qa6 QEi Qbp Qab QaH QJ QfY Qac Qag QVO Qis QiU QN QEZ Qa3 QG Qay Qk5 Qaz Qby QhH Qae.
Import QUk Qb4x QaG.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Import QgD Qah Qadz Qoc QbF QaE QQ QaQ QaH QcO Qac QnF QAv Qni Qady QcU Qic QqQ QN Qay Qad Qbo QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Import HostMemory.
Import Qaa7 Qtf QrF Qig QMb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qa3q QbZ.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

 
Lemma ordinary_routed_cache(a out:S)ev rec op name body:
(exists n,YfR(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP Yi name=Some([], (body,One)) ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall h y r,reached Yz a body h ->
Yl h=Yl a ->evaluate(body,h)=(r,y) ->Yaf r ->
lower<=clock y ->G h ->Ya0 y ev rec /\G y) ->
evaluate(Yz,a)=(None,out) ->lower<=clock out ->G a ->G out.
Proof.
intros Route Lookup Fetch M Fe Gap Low Body Call Time Live.
set(en:=YaY a(n2w op)).
pose proof(Yis Yz a a out _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
set(P:=fun x:S=>Ya0 x ev rec /\G x).
assert(Pcl:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x y SF(St & R);split;[change(Ya0(Yl y)ev rec);now rewrite SF|exact(move x y SF R)]. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM Yz a en z op _ _ ret Route Lookup(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL Yz a en z op _ _ exn Route Lookup(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
}
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(move z(set_locals(locals a)z)eq_refl(proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Rz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YsT entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
pose proof(proj1(proj1 Rz))as(hp & os & fs & warm & Ptr & _).
apply(move u out End).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room entry u hp Mz Ptr Dom Byte _ _(move z entry eq_refl Rz)).
+ exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry) (proj1 Mz)eq_refl _ _ Exec).
+ split;[exact Keys|intros p Bound;apply Words;lia].
Qed.
End Driver.
End QcM3.

Module QcM4.
Import QgD.
Import QT QY QU.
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
Import QeD QajX QQC Qfq Qb8 Qan QaK Qap QTN QFC Qaj Qhk QhE QvG QQ QbZ Qbp Qab QFb QXQ Q8P Qai QJ Qag QafT QUk QW4 Qaa QaR QN Qaq QkW QacP QG Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qa5Z Qbl9 QYy Qu5 QaA QbC Qas QcU QcC QdZ QaCS QnF Qni QBl Qaz QfR Qcf QaV QdI Qac Qb8.

Import QbP0 Qa3q Qcc3 QrF Qaa7 Qov.
Section Self.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.

Theorem ordinary_selfbalance_handler input ctxt s0 k lower(h t:S)ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ygo start(Yh guestFn_op_selfbalance)h ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->
Yaw h ev rec ->YG ev ->w2n rec+104<=w2n ev ->
YdG h bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first h ev ->
let CacheLive:=QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Yau h /\CacheLive h) ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yaw t ev rec /\(Yau t /\CacheLive t).
Proof.
intros D start builder U P(out & Init & Path)Nib SpongePl Pl(BL & LB & BA & AT & AF)GapKey St Fr Gap Ix T CacheLive Rh Body Good Low.
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Mh.
assert(Sponge:w2n YF<=w2n bs)by lia.
assert(Own:owns packet bytes)by(apply Cover;right;auto).
destruct T as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & CapEnd & _).
change(w2n Yy)with scratchStart in Cap;lia. }

refine(YaD3 _ h h t ev cm target r
(fun x=>Yaw x ev rec /\(Yau x /\CacheLive x)) (reached_root _ _)Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q)))_ _ _(conj St Rh)Body Good).
- intros x y Eq(Stx & Rx);split.
+ change(Yaw(Yl y)ev rec);now rewrite Eq.
+ split.
* exact(QgD.Yb8 x y Eq(proj1 Rx)).
* exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x y Eq(proj2 Rx)).
- intros stmt x y o fuel Check Mx(Stx & Rx)Step Flow.
destruct(Ysx stmt x y ev rec fuel o Check Mx Fr(proj1 Stx)Step Flow)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom & _ & Bt & _).
split.
+ assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(YSY x ev rec _ Fr Gap Stx L)as(Clear & _ & Cell).
exact(proj1(YZZ stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+ pose proof(proj1(proj1(proj2 Rx)))as(hp & os & fs & wm & H & _ & Max & _).
assert(K:forall i,List.In i Yie ->FLOOKUP(globals y)i=FLOOKUP(globals x)i).
{ intros i I;apply Keys;apply in_or_app;now right. }
split.
* refine(proj2(YadO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
Mx Own Room Dom Bt H K _(conj(proj1(proj2 Rx))(proj1 Rx)))).
intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
* refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Own Room x y hp Mx H Dom Bt(YdYR stmt x y fuel o Check Mx Step Flow)_(proj2 Rx)).
split;[exact K|exact W].
- intros en z v Site(mid & Fee & Eq)Arg Q Get.
pose proof(Yal4 h mid en ev Mh(proj1(proj1 St))Fr Fee Eq)as Outer.
pose proof Outer as(Dom & B & Keys & Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(YEf ev bs pl rows n bo arr tx log builder msg fence first h en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_ & Live & _ & Reads).
pose proof(proj2(YAN h en ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer))as Pass.
pose proof(YvE bs tx msg fence first en target
(Yk7 bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YFw true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yav7 en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeK en ev rec(proj1 Q))as(sp & Sp & SpBound & Cap).
pose proof(Ya4 _ _ _ _ _ _ _ _ Site Body Get)as Time.
pose proof(Yn _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)
by(intros x X;exact(YHS input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(Ysn en z _(proj1 Men)Get _(or_introl eq_refl)).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(YJO en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YIs en z ev rec Fr Gap Gk High(proj1 Q))as Stack.

split;[exact Stack|].
assert(O:Ygo start(Yh guestFn_get_account)en).
{ exists out;exact(conj Init(Yn _ _ _ _ _ _ Path Site)). }
exact(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia)ltac:(lia)O Hit Get ltac:(lia)Room Cover Arg GapKey ltac:(lia)
(Yk7 bs tx msg fence first h en target Pass Key) (proj2 EnIx) (proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.
End QcM4.

Module Qc8l.
Import Qc8j Qht.
Import QccX QVG QdI Qa6 Qaz.
Import Qu5.
Import Qag QdO QbM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY Qkh Qaa3 QYm QavQ QPb Qasz Qas QeL QU Qke Qm7 Qau Qan QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai Qcf QJ QeR Qac QafT Qbcw Qaa QaR QN QkW QG QBl Qvr Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.

Import Qa5Z QTN QhJ Qa2 QaA QbC QdZ QhK Qan Qaj QT.
Import QccY Qbsj QaVi.
Import Qcmg Qcc3 QrF.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\Ya0 s ev rec.


Theorem ordinary_balance_handler input ctxt s0 k lower h root stack tail l aa ak fb z r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n arr+128 ->
Ygo start fb h ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(fb=Yh guestFn_op_balance \/fb=Yh guestFn_op_extcodehash \/fb=Yh guestFn_op_extcodesize) ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z) ->Yaf r ->lower<=clock z ->
let Live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Ready h /\Live h) ->Ready z /\ Live z.
Proof.
intros D start U P Nib Sponge Pl Bounds Early(out & Init & In)Room Sub Kind Bh Run Good Time Live Rh.
pose proof(Qaa.Yn _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Core:forall en t v a b,
reached fb h(Yh guestFn_get_account)en ->
reached QG.entry_call start(Yh guestFn_get_account)en ->lower<=clock t ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),t) ->
(Ready en /\Live en) ->Ready t /\Live t).
{ intros en t v a b Site Root Low Inv Key Body(Re & Ce).
assert(Origin:Ygo start(Yh guestFn_get_account)en)
by exact(ex_intro _ out(conj Init(Qaa.Yn _ _ _ _ _ _ In Site))).
split.
- exact(YeXd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia)ltac:(lia)ltac:(lia)Origin Room Sub Root Low Inv Key Body Re).
- pose proof Inv as(N & Ien & _ & Ix & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t v _
D U P Nib Sponge Pl ltac:(lia)ltac:(lia)Origin Root Body Low Room Sub Key ltac:(lia)ltac:(lia)
(or_introl(or_intror(conj Hi Fit)))Ix(proj1(proj2(proj1 Re)))Ce)). }
destruct Kind as[->|[->| ->]].
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ YCA YjM false h z r lower root stack tail l _ aa ak
D op_balance_shape(proj1 account_tails_checked)YxT Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ QjY.hash_tail YjM false h z r lower root stack tail l _ aa ak
D op_extcodehash_shape(proj2 account_tails_checked)YxT Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- refine(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ size_tail YBq true h z r lower root stack tail l _ aa ak
D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time _).
intros en t v a b Site Root Low Inv Key Body(Re & Ce).
assert(Origin:Ygo start(Yh guestFn_ext_code_of)en)
by exact(ex_intro _ out(conj Init(Qaa.Yn _ _ _ _ _ _ In Site))).
pose proof(proj1(proj1 Ce))as(hp & os & fs & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
assert(Order:Yah bs tx)by(split;[apply YlI|];lia).
split.
+ exact(YcxR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early Origin Room Sub Root Low Inv Key Body Re).
+ pose proof Inv as(N & Ien & _ & Ix & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en t v lower _ D Origin U P Low Nib Sponge Pl Early Key Hi Fit Body(conj(proj1(proj2(proj1 Re)))Ce))).
Qed.
End Account.
End Qc8l.

Module Qcc4.
Import Qc8k BBCopy QbQ Qht Qa6.
Import QaE.
Import QgD.
Import QT QY QU.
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
Import QeD QajX QQC Qfq Qb8 Qan QaK Qap QTN QFC Qaj Qhk QhE QvG QQ QbZ Qbp Qab QFb QXQ Q8P Qai QJ Qag QafT QUk QW4 Qaa QaR QN Qaq QkW QacP QG Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qa5Z Qbl9 QYy Qu5 QaA QbC Qas QcU QcC QdZ QaCS QnF Qni QBl Qaz QfR Qcf QaV QdI Qac Qb8.

Import QbP0 Qa3q Qcc3 QrF Qaa7 Qov.

Import QdA QbS QcM3 QcM4 QP7 QEZ.


Import QjY Qc8l QmO.

Definition ordinary_balance_entry(pre:S)bs pl rows n bo arr tx log buf dir msg fence first owns :=
Yau pre /\YeO dir(w2n arr+128) (w2n tx)owns pre /\
exists root stack ev rec tail l aa ak,
Yb6 pre root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak pre.

Theorem ordinary_balance_dispatch input ctxt s0 k lower(pre a b:S)op bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ygo start Yz a ->mapped a ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n bo ->
(forall p len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
Yl a=Yl pre ->
ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns ->
YbL start pre ->(op=60 ->YdU a) ->
(op=60 \/(op=49 \/op=63 \/op=59)) ->eval a Yan=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->
let G:=QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start U P(out & Init & Reach)M Nib Sponge Pl Bounds Key Base Room Equal
(Links & Covered & root & stack & ev & rec & tail & l & aa & ak & Inv)Bank Copy Byte Fetch Call Time G Ga.
pose proof Inv as(Nest & ( (X & _) & _) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Ycz pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In op Yz4)by(destruct Byte as[->|[->|[->| ->]]];cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec op _ _(YEX op Simple)(YEW op Simple)Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
pose proof(YfT pre pre h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak E Inv)
as(N & (Xh & Res & _) & Handles).
pose proof(Yb8 pre h E Links)as L.
pose proof(Ym8 dir(w2n arr+128) (w2n tx)owns pre h E Covered)as C.
pose proof Bounds as(_ & _ & BA & _).
destruct Byte as[IsCopy|Byte].
{ subst op.
destruct Bank as(e & d & rest & rt & st & ((Act & _) & _) & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 X))as Act0;unfold YD in Act,Act0;rewrite Act0 in Act;injection Act as <-.
assert(Bf:Yab h ev)by(change(Yab(Yl h)ev);now rewrite E).
assert(Cp:YdU h).
{ intros child A;change(YxD(memory(Yl h))child=true);rewrite Frame.
apply(Copy eq_refl);change(YD(Yl h)child)in A;now rewrite Frame in A. }
pose proof(proj1(proj1 Gh))as(hp & os & fs & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
pose proof Bounds as(_ & _ & _ & AT & _).
assert(Order:Yah bs tx)by(split;[apply YlI|];lia).
destruct(ordinary_copy_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds Order ltac:(lia)
(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Reach At)))Room Base eq_refl Cp Bf
(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles))Body Good Low
(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh)))Gh))as((_ & Stack) & Post).
exact(conj Stack Post). }
assert(Kind:Yh(Ytm op)=Yh guestFn_op_balance \/Yh(Ytm op)=Yh guestFn_op_extcodehash \/Yh(Ytm op)=Yh guestFn_op_extcodesize)
by(destruct Byte as[->|[->| ->]];[left|right;left|right;right];reflexivity).
destruct(ordinary_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds ltac:(lia)
(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Reach At)))Room Base Kind
(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles))Body Good Low
(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh)))Gh))as((_ & Stack) & Post).
exact(conj Stack Post).
Qed.
End Qcc4.

Module Qb5j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb9 QdI Qbj QbQ Qc6 QaQ QbS QJ QfY Qac Qs3 QayV QjA QaG QN.
Import Qc7b Qlr Qot QkL Qlc QP7 QcC QvG Qaz QeD Qan QaR Qai.
Open Scope N_scope.

Import HostMemory.
Import Qcc4 QaE QjU QmO Qmz QlB Qcc QbE.
Local Opaque evaluate Yi guestAst.

 
Lemma Ygvp(start head pre:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf dir msg fence first owns(Live:state 64 HostMemory.HostMemory->Prop):
QbE.driver_prefix head pre ->Live pre ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live pre ->
YiM head msg owns ->
YZ pre bs tx msg fence first owns ->
YeO dir(w2n arr+128) (w2n tx)owns pre ->
(Yau pre /\forall ev,YD pre ev ->Ycx bs tx msg fence first pre ev) /\
ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns.
Proof.
intros Prefix LiveHere(((ev & rec & tail & root & stack & X & Nest & Spill & _) & Keys) &
(Full & Pack & Owned & _) & Targets & Journal)Query Rt Covered.
destruct(Journal Prefix LiveHere pre eq_refl)as(_ & _ & _ & _ & (e & r & aa & ak & _ & _ & _ & Links) & Core & Caller & _).
pose proof Links as((EvA & CurA & _) & T & _).
pose proof(proj1 X)as(Ev & Cur & _).
unfold YD in EvA,Ev;rewrite Ev in EvA;injection EvA as <-.
rewrite Cur in CurA;injection CurA as <-.
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
split.
- split;[exact Caller|].
intros child H;unfold YD in H;rewrite Ev in H;injection H as <-.
destruct(classic(Ysu pre ev rec tail))as[Saved|Fresh].
+ exact(YtE pre bs tx msg fence first ev rec tail Chain Keys Saved).
+ exact(YtR head pre bs tx msg fence first ev owns Query Rt
(YtT head bs msg pre ev rec tail(proj1 Targets)Chain Fresh)).
- split;[exact Caller|split;[exact Covered|]].
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(proj1(Yir start pre bs tx msg fence first Full Pack Owned))as AllRes.
exists root,stack,ev,rec,tail,l,aa,ak.
exact(conj Nest(conj(conj Xi(conj(proj2 AllRes ev rec tail Chain)(fun _ _=>eq_refl)))
(conj Links(Yiw pre _ _ _ _ _ _ _ _ _ _ _ _ T Core)))).
Qed.
End Qb5j.

Module Qcw7.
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
Import Qkh QcH Qh0 Qf3 Qas Qp7 QoU Qac QgK Qo7 Qi0 QaH9 QeX Qad.
Open Scope N_scope.


Import Q2T Qno Qtf Qaf8 QlV Qb9 QaR Qar Qaq Qaz QaD Qh5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma ordinary_cache_motion(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet frames:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->
w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
process_cache_exit start s bs arr tx msg fence first packet ->
YeG s t bs tx msg fence first ->
YqD s t ->
Yfm bs pl rows n bo arr tx log buf msg fence first t frames ->
YmE t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Low BA AT MP Ws
(world & item & owns & bytes & Fence & _ & Owned & Size & Work & _ & Live & Gap & Old & Group)
Pass Motion((w & next & Loc & Place & New & NewGroup) & Journal & _).
pose proof Live as(_ & _ & _ & _ & _ & Name & _).
pose proof New as(_ & _ & _ & _ & _ & Name' & _).
rewrite Ws,Name in Name';injection Name' as <-.
split.
{ exists world,next;exact(conj Loc(conj Place(conj New(conj(Journal _ _ New)NewGroup)))). }
pose proof Group as(hp & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
specialize(Motion hp world item next H Live New).
destruct(Pass _ Group)as(more & T & Incl).
pose proof(YhY t bs tx msg fence first _ _ T NewGroup)as Joined.
exists world,next,(fun b k=>more b k \/Yma world next bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b k),bytes.
refine(conj(or_introl(Incl _ _ Fence)) (conj _(conj(or_introl(Incl _ _ Owned)) (conj Size
(conj Work(conj Place(conj New(conj _(conj _ Joined))))))))).
- intros b len Seg;exact(proj2(proj2(Loc b len Seg))).
- intros b len Seg.
assert(C:forall c k,YV item c k ->YS bs(w2n arr+128-w2n bs)c k).
{ intros c k Sg;specialize(Gap c k Sg);unfold YS;lia. }
pose proof(Motion bs(w2n arr+128-w2n bs)Low ltac:(lia)ltac:(lia)C b len Seg)as Apart.
unfold YS in Apart;lia.
- intros b len Seg Upper;split;[|right;right;right;exact Seg].
destruct(Bounds _ _ Owned)as(Plo & _ & Phi).
assert(C:forall c k,YV item c k ->YS packet 96 c k).
{ intros c k Sg;destruct(Gap c k Sg)as[Early|Late].
- right;lia.
- pose proof(proj1(Old c k Sg Late))as Sep;unfold YS in *;lia. }
pose proof(Motion packet 96 Plo ltac:(lia)ltac:(lia)C b len Seg)as Apart.
unfold YS in *;lia.
Qed.
End Qcw7.

Module Qcw8.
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
Import Qkh QcH Qh0 Qf3 Qas Qp7 QoU Qac QgK Qo7 Qi0 QaH9 QeX Qad.
Open Scope N_scope.


Import Q2T Qno Qtf Qaf8 QlV Qb9 QaR Qar Qaq Qaz QaD Qh5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaEk Ql0 Qiv QfR.
Lemma ordinary_pin_return(start a b:S)bs pl rows n bo arr tx log buf msg fence first packet:
Yb2k a b bs pl rows n bo arr tx log buf msg fence first ->
YeG a b bs tx msg fence first ->
YmE a bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start a bs arr tx msg fence first packet ->
YmE b bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start b bs arr tx msg fence first packet.
Proof.
intros(ws & kb & X & Bundle & Keep)Pass
(world & item & Loc & _ & Live & Journal & Group)
(u & q & owns & bytes & Fence & Gap & Owned & Size & Work & _ & L & Clear & Other & Tables).
destruct(YWl bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp & Pin).
pose proof(proj2(Y4H bs pl rows n bo arr tx log buf msg fence first ws kb X stamp a Pin))as At.
destruct(Y4H bs pl rows n bo arr tx log buf msg fence first ws kb X stamp b(Keep stamp Pin))
as((_ & next & addr & rows0 & (Place & Prefix) & _) & New).
destruct(live_cache_unique a u q world item L Live)as(-> & ->).
destruct(live_cache_unique a ws(fst stamp)u q At L)as(-> & ->).
destruct(Pass _ Group)as(more & T & Incl).
split.
- exists ws,(fst stamp);exact(conj Loc(conj Place(conj New(conj Journal
(Yd8 b bs tx msg fence first _ _ T Incl))))).
- destruct(Pass _ Tables)as(wide & R & Sub).
exists ws,(fst stamp),owns,bytes.
exact(conj Fence(conj Gap(conj Owned(conj Size(conj Work(conj Place(conj New(conj Clear(conj Other
(Yd8 b bs tx msg fence first _ _ R Sub)))))))))).
Qed.
End Qcw8.

Module Qcw9.
Import Qk4 QaIX QqV QpW.
Import QccS.
Import QbZw.
Import QccT Qgx.
Import QccU QV4 Qkv Quj.
Import QccV.
Import Qi0 Qb5g QoQ.
Import QvG QccW Qot QeD Qdp.
Import QccZ QbQ.
Import Qht Qa6.
Import QaV.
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
Import QgD Qho QjJ Qas QU QdI QdJ Qb8 QeJ QaK Qa1 Qbj Qcc QaE Qqr Qa5 QaQ QbS QlB QcO Qsl Qcf QJ Qac Qag QaOO Qgp Qajx QnF QjU QiS Qmz QcU Qic QN Qaq Qar QG Qbh Qad QcC Qae.
Import QuH Qaz.
Import Qp8 BBCopy QbQ.
Import Qbsg QoQ Qi0.
Import Qbsh Qsq QeD Qot QkL Qlr QaA QaR QaD QP7 QA1 Qaj.
Import Qbp9 Qep Qh8 QiR Qab QQ.
Import Qap QAa Qgd.
Import QwJ Qcc0 Qu5 QjY QdZ Qan Qeg.
Import QmO.
Import QwG QbUi QcL Qau Qai.
Import QbC Qaa.
Import QaLx Qmk Qgj.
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

Import QlJ QuH QGB QbPU QwE QaLx QEK QA1 QG Qap Qaz QaD Qac Qc5.
Import SourceSemantics.

Import Qcw7 QiD Qfq Qb9 Qcc Qb8 QrF Qaa7 QaBb QayE QbnY QaJm QaJo QaJn Qsq Qig Qah Qmz Q2T Qs3 QtY Qkh QuO QjA QeX QeJ Qax2 QbS QoQ QatZ QblX.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qic QaEk Qcw8 QaHa Qdi Qay QaH QiT Qca Qak.
Definition YjU8(head pre a b:S)lower:=
exists pc,let y:=Yjq(dec_clock pre)b pc in
evaluate(YU,dec_clock pre)=(None,y) /\Yal Yap y=true /\
lower+1<=clock y /\a=Ybj(Ya2(dec_clock pre))pc /\
eval(dec_clock pre)(Ya7(strlit "ev")0)=Some pc /\
forall j,~YbM(dec_clock pre)y j.

Lemma YgvA input ctxt s0 k lower(head pre a b:S)bs pl rows n bo arr tx log buf msg fence first owns(Live:S->Prop) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YiM head msg owns ->
YXS start(lower+1) ->
(forall p len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
QbE.driver_prefix head pre ->Yal Yap pre=true ->
YjU8 head pre a b lower ->
Live pre ->YgT start head bs pl rows n bo arr tx log buf msg fence first Live pre ->
Yhu bs pl rows n bo arr tx log buf msg fence first pre ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->
~Yer a op ->List.In(w2n op)Yfi ->List.In(w2n op)Ynv ->
YZ pre bs tx msg fence first owns ->
YZ b bs tx msg fence first owns ->Yau b ->
Yb2k a b bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Init U P Query Launch Base Prefix On(pc & Iter & Again & High & -> & Pc & NC)
AtHead Head Storage Site Fetch Run No Writer Byte Pre Post Links.
set(y:=Yjq(dec_clock pre)b pc)in *.
destruct(YaQ YI YU(dec_clock pre))as(j & W).
set(R:=fun x:S=>YZ x bs tx msg fence first owns /\Yau x).
assert(Tables:forall x,R x ->YZ x bs tx msg fence first owns /\
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\Yau x).
{ intros x(T & L);exact(conj T(conj(Yd8 x bs tx msg fence first _ _ T Base)L)). }
destruct Head as(Bank & Packet & Targets & Journal).
destruct(Journal Prefix AtHead pre eq_refl)as(_ & _ & _ & _ & _ & _ & Caller & _).
assert(Old:YqW start bs pl rows n bo arr tx log buf msg fence first pre).
{ destruct Packet as(F & B & O & Order);exact(conj F(conj B(conj O(conj Order Storage)))). }
assert(H:YgT start head bs pl rows n bo arr tx log buf msg fence first R pre).
{ exact(conj Bank(conj Packet(conj Targets(fun p _=>Journal p AtHead)))). }
assert(Final:R y)by(exact(conj(Ya1 b y bs tx msg fence first eq_refl owns Post)
(Yb8 b y eq_refl Links))).
exact(proj2(proj2(Ydsr input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns R
D Init U P Query Tables Launch pre y j Prefix On Iter Again High W(conj Pre Caller)Final Old H
pc b op(NC j)Pc Site Fetch Run eq_refl No Writer Byte))).
Qed.
End Qcw9.

Module QaKo.
Import Qcw8 QaEk.
Import Qk4 QaIX QqV QpW.
Import QccS.
Import QbZw.
Import QccT Qgx.
Import QccU QV4 Qkv Quj.
Import QccV.
Import Qi0 Qb5g QoQ.
Import QvG QccW Qot QeD Qdp.
Import QccZ QbQ.
Import Qht Qa6.
Import QaV.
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
Import QgD Qho QjJ Qas QU QdI QdJ Qb8 QeJ QaK Qa1 Qbj Qcc QaE Qqr Qa5 QaQ QbS QlB QcO Qsl Qcf QJ Qac Qag QaOO Qgp Qajx QnF QjU QiS Qmz QcU Qic QN Qaq Qar QG Qbh Qad QcC Qae.
Import QuH Qaz.
Import Qp8 BBCopy QbQ.
Import Qbsg QoQ Qi0.
Import Qbsh Qsq QeD Qot QkL Qlr QaA QaR QaD QP7 QA1 Qaj.
Import Qbp9 Qep Qh8 QiR Qab QQ.
Import Qap QAa Qgd.
Import QwJ Qcc0 Qu5 QjY QdZ Qan Qeg.
Import QmO.
Import QwG QbUi QcL Qau Qai.
Import QbC Qaa.
Import QaLx Qmk Qgj.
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

Import QlJ QuH QGB QbPU QwE QaLx QEK QA1 QG Qap Qaz QaD Qac Qc5.
Import SourceSemantics.

Import Qcw7 QiD Qfq Qb9 Qcc Qb8 QrF Qaa7 QaBb QayE QbnY QaJm QaJo QaJn Qsq Qig Qah Qmz Q2T Qs3 QtY Qkh QuO QjA QeX QeJ Qax2 QbS QoQ QatZ QblX.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition ordinary_storage_entry(start head pre:S)bs pl rows n bo arr tx log buf dir msg fence first
(owns:word 64->N->Prop) (Live:S->Prop):=
YgT start head bs pl rows n bo arr tx log buf msg fence first Live pre /\
Yhu bs pl rows n bo arr tx log buf msg fence first pre /\
YiM head msg owns /\
exists sel,YeO dir(w2n arr+128) (w2n tx)sel pre /\
Yf9 sel pre /\forall p len,sel p len ->owns p len.

Theorem ordinary_storage_dispatch input ctxt s0 k lower(head pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz a ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->
(forall p len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
QbE.driver_prefix head pre ->Yal Yap pre=true ->lower+1<=clock pre ->
Yl a=Yl pre ->Yce a ->
((w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)Ynv) ->
(List.In(w2n op)Ynv ->YZ b bs tx msg fence first owns ->Yau b ->
Yb2k a b bs pl rows n bo arr tx log buf msg fence first) ->
(w2n op=85 ->forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->Ywo lower a ev rec) ->
(w2n op=255 ->forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->Yvt a ev rec) ->
eval a Yan=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->
let G:=QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
ordinary_storage_entry start head pre bs pl rows n bo arr tx log buf dir msg fence first owns G ->
G a ->G b.
Proof.
intros D start M Site U P Out Nib Sp Pl Bounds Gap Base Room Prefix On Cut Eq Stack Kind Launch Writes Fields Fetch E Time G
(Heads & Storage & Query & sel & ReadSel & Clear & Pick)Live.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre(eq_sym Eq)Live)as Pre.
pose proof Heads as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & Order0) & (Targets & _) & Journal).
destruct(YaJ _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Eq).
pose proof(Journal Prefix Pre a Eq)as(Tables & Sponge & Bl & End & Warm & Core & Caller & Jname & Jcap).
pose proof Warm as(e & r & aa & ak & _ & _ & _ & Links).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold YD in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(Yhz pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yir start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yk0 pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(proj1(proj1 Pre))as Rt.
assert(Target:Yl5 bs tx msg fence first pre ev).
{ destruct(classic(Ysu pre ev rec tail))as[Saved|Fresh].
- exact(YtE pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head pre bs tx msg fence first ev owns Query Rt
(YtT head bs msg pre ev rec tail Targets Chain Fresh)). }
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
assert(BufA:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
pose proof(Ycz pre ev rec X)as Small.
pose proof(proj2(Yir start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaK a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(Yim pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(Order:Yah bs tx).
{ pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & SizeM & First & _).
split;[apply YlI|];lia. }
assert(Handler:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
YUV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower).
{ intros wide Incl.
destruct Kind as[Byte|Start].
2:{ assert(Cases:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/ (w2n op=244 \/w2n op=250)).
{ unfold Ynv in Start;cbn[List.In]in Start;intuition congruence. }
destruct Cases as[Paid|[Paid|Quiet]].
{ pose proof(YeYR(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space(proj2 Links)U P
BufA(YfS bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old
Ca Nest Res(Ysf pre a bs tx msg fence first ev Eq Log)
(YxI pre a msg Eq Pack)(Yz0 pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Y9U sel pre a Eq Clear) (Ym8 _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold YUV.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[Y4N];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg & _).
assert(Name:Ym9(strlit "op_create")=Yh(Yaz 240))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg & _).
assert(Name:Ym9(strlit "op_create2")=Yh(Yaz 245))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(YeYY(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space(proj2 Links)U P
BufA(YfS bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old
Ca Nest Res(Ysf pre a bs tx msg fence first ev Eq Log)
(YxI pre a msg Eq Pack)(Yz0 pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Y9U sel pre a Eq Clear) (Ym8 _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold YUV.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[Y4N];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg & _).
assert(Name:Ym9(strlit "op_call")=Yh(Yaz 241))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg & _).
assert(Name:Ym9(strlit "op_callcode")=Yh(Yaz 242))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(YeY0(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space(proj2 Links)U P
BufA Quiet Time Bl Gap End Old
Ca Nest Res(Ysf pre a bs tx msg fence first ev Eq Log)
(YxI pre a msg Eq Pack)(Yz0 pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Y9U sel pre a Eq Clear) (Ym8 _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold YUV.
destruct Quiet as[Q|Q];rewrite Q in Handler |- *;cbn[Y4N];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg & _).
assert(Name:Ym9(strlit "op_delegatecall")=Yh(Yaz 244))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg & _).
assert(Name:Ym9(strlit "op_staticcall")=Yh(Yaz 250))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
}
destruct Byte as[IsSload|[IsStore|IsDestruct]].
- assert(Fetch84:eval a Yan=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
unfold YUV;rewrite IsSload;cbn[Y4N];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg & _).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Ym9(strlit "op_sload")=Yh guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(YeYV input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
ws dir floor packet stop wide sel D Site Fetch84 E Xa Fr Space(proj2 Links)U P Time BufA Old
Caller(YfS bs tx msg fence first pre a ev Eq Target)
Gap Bounds Room(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))
(Y9U sel pre a Eq Clear) (Ym8 _ _ _ _ pre a Eq ReadSel)
call z res At eq_refl Run Good Reg)as(St & Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )].
- assert(Fetch85:eval a Yan=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
unfold YUV;rewrite IsStore;cbn[Y4N];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg & _).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Ym9(strlit "op_sstore")=Yh guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(YeY8 input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
((ev,rec)::tail)ws dir floor packet stop wide sel D Site Fetch85 E Xa Fr Space(proj2 Links)U P
Caller(YfS bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Y9U sel pre a Eq Clear) (Ym8 _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl call z res At eq_refl Run Good Reg)as(Rz & St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(Fetch255:eval a Yan=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
unfold YUV;rewrite IsDestruct;cbn[Y4N];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg & _).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Ym9(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(YeYS input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch255 E Xa Fr Space(proj2 Links)U P
Caller(YfS bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old
Ca Nest Res(Ysf pre a bs tx msg fence first ev Eq Log)
(YxI pre a msg Eq Pack)(Yz0 pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Y9U sel pre a Eq Clear) (Ym8 _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
call z res At eq_refl Run Good Reg)as(Rz & St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)Yfi).
{ destruct Kind as[[->|[->| ->]]|Start];try(cbn;tauto).
destruct Start as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];cbn;tauto. }
assert(Transfer:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
YZ a bs tx msg fence first wide ->
Ybr b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yau b).
{ intros wide Incl T0.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower Ma Writer(Handler wide Incl))as Leaf.
exact(proj1(Yb6j bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a b op lower
Fetch Ma(Incl _ _(Base _ _(or_intror(conj eq_refl eq_refl))))Room Leaf E Time
(conj(conj(conj T0(proj2(proj1 Live)))Caller)Stack))). }
assert(Move:YeG a b bs tx msg fence first).
{ intros Q T0;pose proof(YhY a bs tx msg fence first owns Q(proj1(proj1 Live))T0)as Both.
eexists;split;[exact(proj1(proj1(Transfer _(fun _ _ H=>or_introl H)Both)))|intros;now right]. }
destruct(Transfer owns(fun _ _ H=>H)(proj1(proj1 Live)))as(Reg & Linked).
split;[exact Reg|].
destruct Kind as[Byte|Start].
2:{ exact(ordinary_pin_return start a b bs pl rows n bo arr tx log buf msg fence first packet
(Launch Start(proj1 Reg)Linked)Move(proj1(proj2 Live))(proj2(proj2 Live))). }
assert(Post:Yfm bs pl rows n bo arr tx log buf msg fence first b((ev,rec)::tail) /\YqD a b).
{ destruct Byte as[IsRead|[Store|Destruct]].
- assert(ActiveAt:forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<=clock x ->
Ybzz start head bs pl rows n bo arr tx log buf msg fence first G x ->
forall z,Yl z=Yl x ->
YlD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z).
{ intros x Past _ _((Lx & (_ & _ & _ & J) & _) & _)z F.
destruct(J Past Lx z F)as(_ & _ & _ & _ & Act & _);exact Act. }
pose proof(YdKB input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Ybzz start head bs pl rows n bo arr tx log buf msg fence first G)D U P ActiveAt
(Yfaw start head bs pl rows n bo arr tx log buf msg fence first G lower))as Step.
destruct(Step pre Prefix On ltac:(lia) (conj(conj Pre(conj Heads Storage))(conj Keys Targets))a b op Eq Site Fetch E Time Move
ltac:(rewrite IsRead;cbn;intuition discriminate)root stack ev rec tail l Nest Chain AllRes Xa Buf IsRead)as(_ & Obs & Keep).
unfold w2w in Fetch;rewrite IsRead in Fetch.
exact(YdEA input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Fetch E Move Nest Xa Res Old
(YbQQ a b root stack ev rec tail l Nest Xa Obs Keep)).
- specialize(Writes Store ev rec Entry Fr Space).
unfold w2w in Fetch;rewrite Store in Fetch.
destruct(YdbA input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Core Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old)as(_ & Obs & Keep).
exact(Yd0i input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old
(YbQQ a b root stack ev rec tail l Nest Xa Obs Keep)).
- unfold w2w in Fetch;rewrite Destruct in Fetch.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
pose proof T as(hp & _ & _ & _ & Ptr & _).
destruct(YdrX input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch E Time Layout(proj2(proj2(proj2 Links))) (YfS bs tx msg fence first pre a ev Eq Target)
Jname(Fields Destruct ev rec Entry Fr Space)Bl End Ca Nest Xa Ptr BufA Res(Ysf pre a bs tx msg fence first ev Eq Log)
(YD6 pre a Eq Order0)(YxI pre a msg Eq Pack)
(Yz0 pre a bs tx msg fence first Eq Owned)Move Old)as(_ & Post & Motion).
exact(conj Post Motion). }
pose proof Bounds as(_ & LB & BA & AT & _).
change(2701132496<=w2n bs)in Sponge.
exact(ordinary_cache_motion start a b bs pl rows n bo arr tx log buf msg fence first packet((ev,rec)::tail)
ltac:(lia)ltac:(lia)AT Room(Yao _ _(proj1 ws_pointer_after_init)(Yz,a)(proj1 Ma)eq_refl _ _ E)
(proj2(proj2 Live))Move(proj2 Post)(proj1 Post)).
Qed.
End QaKo.

Module Qc8m.
Import Qf3 Qho QcO QYI QcH QgD.
Import Qaa.
Import Qfq.
Import QU.
Import QT Qf7 QZ.
Import QaR.
Import QqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgj BBCopy Qatc Qavd Quj QaJS Qb9 QGm QY Qgw QeJ QcK QaK Qcc QbQ QQ QbS Qab Qkv Qxg QJ Qac Qag QatZ Q3O QV4 Qmz QGU QeX QjA QN QG Qad Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaEH Quj QdA Qc5 Qb8 Qap QaE Qgp Qus QcMT QaLx Qbp.
Import lemmas.
Import asm.
Import list.
Import extra.


Import QbUi QblX QrF Qi0 QaTn QgK Qno QlV QjB QXe Qh0 QfR Qtf QnF QcU QaG Qas Qaz QaA Qaq Qad Qae QbHS Qub QcC.
Import ListNotations.

Definition ordinary_log_entry(start pre:S)bs tx msg fence first dir:=
Yau pre /\Yt4 start pre /\YrE pre msg /\
Yrv pre bs tx msg fence first /\Y7 pre /\
Yx0 pre dir(w2n tx) /\
forall ev rec tail,YaK pre ev rec tail ->YYf msg pre((ev,rec)::tail).

Theorem ordinary_log_dispatch(start pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (op:word 8)lower:
mapped start ->reached QG.entry_call start Yz a ->
List.In(w2n op)YmA ->Yl a=Yl pre ->
YbL start pre ->ordinary_log_entry start pre bs tx msg fence first dir ->
YdU a ->Yce a ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n(YE bs) ->
eval a Yan=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros M Site In Same Bank(Links & Full & Floor & Own & Arena & Limit & Gap)Copy Stack Owned Room Bound Fetch Call Cut G
(Reg & (world & item & Loc & Placed & Cache & Journal & Group) &
(u & q & more & bytes & Region & MsgGap & Packet & Size & Work & Place & L & Away & Clear & Tables)).
destruct(live_cache_unique a world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)Yfi)by(destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto).
assert(Transfer:forall wide:word 64->N->Prop,wide packet(w2n stop-w2n packet) ->
YZ a bs tx msg fence first wide ->
Ybr b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros wide P T.
pose proof(YeOV start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide op lower
M Site In Same Bank Full Floor Own Arena Copy Limit)as Handler.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower Ma Writer Handler)as Leaf.
exact(proj1(proj1(Yb6j bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a b op lower
Fetch Ma P Room Leaf Call Cut(conj(conj(conj T(proj2 Reg))(Yb8 pre a Same Links))Stack)))). }
assert(Move:forall X,YZ a bs tx msg fence first X ->YZ b bs tx msg fence first X).
{ intros X T;pose proof(YhY a bs tx msg fence first owns X(proj1 Reg)T)as Both.
exact(Yd8 b bs tx msg fence first X _(proj1(Transfer _(or_introl Owned)Both))(fun p k H=>or_intror H)). }
split;[exact(Transfer owns Owned(proj1 Reg))|].
assert(Key:Yamg world item bs /\w2n world+40<=w2n bs).
{ pose proof Cache as(top & _ & _ & _ & _ & _ & (_ & Tab) & _ & Fit & _).
pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold Yj in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
split;[|lia].
intros p len[(-> & ->)|Seg];unfold YS;[lia|].
destruct(Loc p len Seg)as([Low|High] & _);lia. }
destruct Key as(Apart & Small).
assert(Prefix:YbB a world item(YE bs)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ refine(YNO a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len R;specialize(Apart p len R);unfold YS in *;lia. }
destruct Bank as(ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _).
assert(Chain:YaK pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Inv) & _).
pose proof(proj2(Yir start pre bs tx msg fence first Full Floor Own)
ev rec tail Chain ev rec(or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Ia:xinv ev rec tail l a)by(change(xinv ev rec tail l(Yl a));now rewrite Same).
assert(Ba:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Same).
assert(Aa:Y7 a)by(change(Y7(Yl a));now rewrite Same).
assert(Ga:YYf msg a((ev,rec)::tail)).
{ change(YYf msg(Yl a) ((ev,rec)::tail));rewrite Same;exact(Gap ev rec tail Chain). }
destruct(Yc4q start a b root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first world item(YE bs)
M Site Range Fetch Nest Ia Ba Aa Copy(Ysf pre a bs tx msg fence first ev Same Res)Ga Small Loc Prefix Placed Call)as(Pl & Li).
split.
- exists world,item;exact(conj Loc(conj Pl(conj Li(conj Journal(Move _ Group))))).
- exists world,item,more,bytes;exact(conj Region(conj MsgGap(conj Packet(conj Size(conj Work(conj Pl(conj Li(conj Away(conj Clear(Move _ Tables)))))))))).
Qed.
End Qc8m.

Module Qc8n.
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
Import QaA QY QT QX0 QU QZ QaD Qge QQ Qab QJ Qac Q81 Qjo Qie Qmy QaGw QaG QaR QN Qaq Qar QaO Qad Qbm QaT Qae.
Import Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

 
Definition Yakq {F}(s:state 64 F)bs tx(log:word 64)msg fence first addr:=
exists owns b len,YZ s bs tx msg fence first owns /\
owns b len /\((w2n addr+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n addr) /\
~(w2n log<=w2n addr<w2n log+YH)) /\YA b len addr.

Lemma YgvK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->YPn s t hp stop log ->
Yakq s bs tx log msg fence first addr ->
Yakq t bs tx log msg fence first addr /\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W(owns & b & len & Rt & O & L & Cell).
pose proof(Yp6 s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:YR bs pl rows n bo arr tx log builder fence first log YH)
by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists(fun p k=>owns p k \/YR bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+ exact(YU5 s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After
(or_intror Reg)Bs Ts Dom Byte(fun a K A=>W a(or_introl K)A)).
+ exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & Gap & Fm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold YA in Cell;apply W;[left;lia|].
exact(proj2 L).
Qed.

Lemma YgvL {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:
Yakq s bs tx log msg fence first addr ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key /\Ya s(strlit "value")value /\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
memory t addr=memory s addr.
Proof.
intros(owns & base & len & R & Own & Above & Cell)Member Field M T Body.
pose proof R as(hp & old & fresh & warm & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _ & Bounds).
destruct(Ybg s tx tx_rows fresh spec Tx Member)as(pre & row & post & Rows & Binding).
pose proof Binding as((_ & Actual) & _ & _).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready & Apart).
destruct(Bounds _ _ Own)as(Lo & Size & End).
destruct Body as[(key & value & K & V & Run)|Run].
- exact(YjU s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End
(proj1(YeZ _ _)Apart _ _ Own)Cell).
- apply(Yu7 s t row hp ret Ready(proj1 M)T Run).
intros(x & k & Seg & C);pose proof(Apart _ _ x k Own Seg);unfold YA,YS in *;lia.
Qed.

Lemma YjVp {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr
(Map:mapped start)
(Layout:Yak s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YH<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):
Ya s(strlit "value")value ->
reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Yakq s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(YCk root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & Te & Ke & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:Yo en stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(YgvK s en bs pl rows n bo arr tx log builder msg fence first hp stop addr
Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)Domain Byte Frame Item)as(Next & Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
assert(Slot:Yj en tx(record_offset spec)=Word tab).
{ rewrite <-Field;unfold Yj;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yl t)addr=memory s addr);rewrite End.
exact(eq_trans(YgvL en last bs tx log msg fence first spec tab v addr
Next Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))Keep).
Qed.

Lemma YjVo {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr
(Map:mapped start)
(Layout:Yak s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YH<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):
reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yakq s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(Yayf root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(en & last & v & Seen & Eval & End & Live & Table & Key & Old & _ & hp & top & Ptr & Stop & Al & Span & Bs & Ts & Dom & Byte & Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(Yl t)addr=memory s addr);rewrite End.
destruct(YgvK s en bs pl rows n bo arr tx log builder msg fence first hp top addr
Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next & Keep).
exact(eq_trans(YgvL en last bs tx log msg fence first spec tab v addr
Next Member(eq_trans(Old _(transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen)Table(or_intror Eval))Keep).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import alignment.
Import QaA Qf8 QbL Qbe QaB Qb9 Qa6V QaQ8 QdP QT QX0 Qro QaBE Qdl FirstDirectRows QGT Qqa Qt5 Qy3 Qap QlZ Qij QaD QaV QQ Qa6 QeV Qat QsS Qd7 QDh Qh7 Qao QJ Qac Qalx QaG QaR QN Qaq QtW Qa3 Qaz Qby QaO Qad Qav Qaeo Qae.
Import QxD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Local Example journal_parameters:
sget(Qh7.params(strlit "jset"))(strlit "key")=Some One /\
sget(Qh7.params(strlit "jset"))(strlit "value")=Some One /\
sget(Qh7.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YeNh {F}(x y:state 64 F)bs tx log msg fence first addr:
Yl y=Yl x ->Yakq x bs tx log msg fence first addr ->Yakq y bs tx log msg fence first addr.
Proof.
intros Eq(owns & b & n & R & Rest).
exists owns,b,n;exact(conj(Ya1 x y bs tx msg fence first Eq owns R)Rest).
Qed.

Theorem YjVn {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:
Yb5v u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
Yakq u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M & Ru & _ & J & Cap & Ts & row & rest & Row & ->)Before After Hg En Run Item.
destruct(YaB0 u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab & T & Slot).
pose proof(QtW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in *.
assert(Ms:mapped s)by(destruct M as(C & D);split;[exact C|exact D]).
pose proof(Yhy u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk & Sv & Dk).
destruct Hg as[->| ->].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QGT.Yawp)as ->.
destruct(So _ _ Sk)as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] & V & Shv);try discriminate Shv.
exact(YjVp _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr
Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run(YeNh u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QGT.Yawn)as ->.
destruct(So _ _ Dk)as([[key]| |] & K & Sh);try discriminate Sh.
exact(YjVo _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr
Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run(YeNh u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem YjVZ {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(Yh guestFn_set_transient_storage)e q u ->YJ q g args ->g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->
Yakq u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(Yc9a e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:Yeu g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcG u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)
as(ret & ->).
exact(YjVn u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr
Owner Before After Kind Enter Run Item).
Qed.
Definition YjU4 {F}(e:state 64 F)bs tx log msg fence first addr:=
forall u t g args ret,
lreach Yzj e(panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
Yakq u bs tx log msg fence first addr ->memory t addr=memory u addr.

Lemma YjV0 {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
sok(params(strlit "set_transient_storage"))e ->YjU4 e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Call))). }
exact(YjVZ e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr
M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I Item).
Qed.

Theorem YjV1 {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(Yzj,e)=(Some(panSem.Return ret),t) ->
Yakq e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(YjV0 e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
destruct Item as(owns & base & len & Rt & O & High & Cell).
pose proof Rt as(hh & _ & _ & _ & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(E:hh=h)by(unfold Yo in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold YA in Cell;lia. }
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite YD0 in Hi;lia).
cbn[Yzj Yh guestFn_set_transient_storage body]in Run.
destruct(YvS Yzj e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YatL)as ->.
destruct(Yjn(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1 & W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(YvS _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(YcV _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(YbP 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(proj1 High)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & Be2 & _).
pose proof(Yp6 e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/YR bs pl rows n bo arr tx log builder fence first p k).
assert(R2:YZ x2 bs tx msg fence first wide).
{ refine(YaI1 e x2 bs tx msg fence first wide Both _(proj1 Order)(proj2 Order)_ _ _ _).
- right;left;apply Qf8.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:Yakq x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite <-Same.
destruct(YaLE _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(YcV _ _ _ _ C Ln)as C2.
destruct(YvS _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(YdY _ _ _ _ _ _ _ _ Yet D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(YdK(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(YaB(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(Y6N _ _ _ _ E5)as(_ & G5 & _ & Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Yni in D.
injection D as <-;injection E as <-;apply YaaM;[lia|].
change(w2n h+8*4<dimword 64);rewrite YD0 in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4' & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:YZ x5 bs tx msg fence first wide).
{ refine(YEO x2 x5 bs tx msg fence first h(Yaa h(n2w 32))wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold Yo;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yaa;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:Yakq x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest Item5)(Keep a(Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem YjV5 {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
lreach(Yh guestFn_op_tstore)h p y ->YJ p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yaf r ->
Yakq y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(YaEO h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(YcV _ _ _ _(proj1 M)L)as C.
assert(Quiet:Yeu(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(QtW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YayD)as ->.
exact(YjV1 _ t bs pl rows n bo arr tx log builder msg fence first ret addr
Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run(YeNh y(set_locals ls(dec_clock y))bs tx log msg fence first addr eq_refl Item)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qata QT QxC Qy3 QZ Qap QkV QQ QjK Qao QJ Qalx Qi8 QN Qa3 Qad.
Import QxD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Theorem YjV4 {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
lreach(Yh guestFn_op_tstore)h p y ->YJ p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
w2n kb+32<=w2n bs ->Yakq h bs tx log msg fence first addr ->
Yakq y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit(owns & base & len & R & Item & Floor & Cell).
pose proof(proj1 M)as C;pose proof(YsU ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->YEn ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S & _)Q;subst a;rewrite Yq in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[Yh guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[YJ]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply Yew in L;destruct L as[[E0 _]|[L|(x1 & E1 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1 & G1 & D1 & B1 & C1 & _).
assert(C1':code x1=Yi)by(rewrite C1;exact C).
apply Yhi in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Run2 & _ & _ & L)];[nc E0 Hc|].
destruct(Yasw x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2 & D2 & B2 & C2 & M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=Yi)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply Yhi in L;destruct L as[[E0 _]|(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & _ & _ & L)];[nc E0 Hc|].
destruct(Yasw x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3 & D3 & B3 & C3 & M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=Yi)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply Yew in L;destruct L as[[E0 _]|[L|(x4 & E4 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(Ybcr x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4 & D4 & B4 & C4 & L4 & M4).
assert(Cx4:code x4=Yi)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply Yl1 in L;destruct L as[[E0 _]|(v5 & Ev5 & _ & L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(YbaI x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6 & D6 & B6 & C6 & L6 & M6).
assert(Cx6:code x6=Yi)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply Yl1 in L;destruct L as[[E0 _]|(v7 & _ & _ & L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x8 & _ & L)]];[nc E0 Hc| |exfalso;refine(YnX _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
refine(YbTX h x7 bs tx msg fence first owns _(w2n bs)R Tables Prefix(N.le_refl _)_ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top & _ & _ & _ & H & _ & Cap & _).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:YEn ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite(M6 a(proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a(Off 64 a ltac:(lia)Side)(Off 184 a ltac:(lia)Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia)Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia)Side)).
rewrite M1;reflexivity.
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
Import Qd6 Qbe Qkh Qxu QaVh Qaqw QaGx QaWQ QT QlJ Qel Qgw Qfq Qb8 QeJ QFB Qy3 QEK QaK Qap QFC QbQ Qaj QuH QGB QaD QaV QhE Qnf QQ Qa6 QbS QEi Qbp QqM Qab QJ QfY Qag Qalx QcL9 QUk QW4 QcMa QcMb Qis QeX QaG QN Qaq Qa3 QG Qk5 Qaz Qby Qae.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Theorem Ygv6 {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
scratchStart<=w2n rec ->Yaw h ev rec ->
evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
w2n kb+32<=w2n bs ->
w2n kb+32<=w2n addr ->Yls ev rec addr ->cellP h ev rec addr(memory h addr) ->
Yakq h bs tx log msg fence first addr ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Past Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & Top & FitM & _).
assert(Bounds:w2n kb+32<=w2n addr /\w2n addr+8<=scratchStart).
{ destruct Mode as(owns & base & len & (top & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O & High & Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold YA in Cell;lia. }
destruct Bounds as(AfterMsg & LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(YZa(Yh guestFn_op_tstore)h P Move YJD _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At Current En Body Flow.
exact(YBk _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs & VsArgs & Lk & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbP 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YIs x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(YVx z ev rec _ _ LowWord Stack
(eq_trans(Words addr(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YIs x z ev rec Fr Gap
(YaeK x z args b ls rt o(YcV _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
exact(YVx z ev rec _ _ LowWord Stack
(eq_trans(YjV5 h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow
(YjV4 h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.
End Qc8n.

Module Qc8o.
Import Qc8k BBCopy QbQ Qht Qa6.
Import QaE.
Import QgD.
Import QT QY QU.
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
Import QeD QajX QQC Qfq Qb8 Qan QaK Qap QTN QFC Qaj Qhk QhE QvG QQ QbZ Qbp Qab QFb QXQ Q8P Qai QJ Qag QafT QUk QW4 Qaa QaR QN Qaq QkW QacP QG Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qa5Z Qbl9 QYy Qu5 QaA QbC Qas QcU QcC QdZ QaCS QnF Qni QBl Qaz QfR Qcf QaV QdI Qac Qb8.

Import QbP0 Qa3q Qcc3 Qaa7 Qov.

Import QdA QbS QcM3 QcM4 QP7 QEZ.


Import QjY Qc8l QmO.


Import Qc8n QbPU QbTR QbHS Qcn Qah QFB QEK QuH QGB QlJ Qb9 QaWQ QaG Qaq QaD Qh5 Qig Qy3 Qnf Qk5 QrF.
Import Parameters.

Theorem ordinary_tstore_dispatch input ctxt s0 k lower(pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz a ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->Ybt a log ->
(forall p len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
Yl a=Yl pre ->Yau pre ->YbL start pre ->
eval a Yan=Some(ValWord(n2w 93)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start M0 Site Bounds KeyGap Names Base Room Equal Links(ev & rec & tail & root & stack & X & Nest & _)Fetch Call Cut G Ga.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Ycz pre ev rec X)as Floor.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yj5 input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hi).
rewrite Bs in B;injection B as <-.
destruct(Ylm input ctxt s0 k a _ _ D Site(reached_root _ _))as(bs0 & B & K0).
rewrite Bs in B;injection B as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In 93 Yz4)by(cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec 93 _ _(YEX 93 Simple)(YEW 93 Simple)Fetch M Fr Gap Floor _ Call Cut Ga).
intros h y r At Frame Body Good Tick(Reg & Cold & Cache).
change(reached Yz a(Yh guestFn_op_tstore)h)in At.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(Yn _ _ _ _ _ _ Site At)as Hit.
pose proof(eq_trans Frame Equal)as E.
pose proof(Yb8 pre h E Links)as L.
pose proof(Yei pre h ev rec(f_equal(@Yx _)E)X)as St.
assert(Gl:globals h=globals a)by exact(f_equal(@globals _ _)Frame).
assert(J:Ybt h log)by(unfold Ybt;rewrite Gl;exact Names).
rewrite <-Gl in Key,K0.
assert(Keep:forall more,YZ h bs tx msg fence first more ->
Ybr y bs pl rows n bo arr tx log buf ws dir floor msg fence first more packet(w2n stop-w2n packet) /\Ya0 y ev rec).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(YhY h bs tx msg fence first owns more(proj1 Reg)T)as All.
destruct(YeZd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p l Q=>or_introl(Base p l Q))Room Bounds start h y ev rec kb r M0 Hit Fr Gap Key Lo Hi KeyGap J K0 Order
(proj1 St)(conj(conj All(proj2 Reg))L)Body Good)as(((Rw & Cat) & _) & End).
exact(conj(conj(Yd8 y bs tx msg fence first more wide Rw(fun p l H=>or_intror H))Cat)End). }
destruct(Keep owns(proj1 Reg))as(R & End);split;[exact End|split;[exact R|]].
assert(Msg:Yak h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exact(Yd8 h bs tx msg fence first _ owns(proj1 Reg) (fun p len A=>Base p len(or_introl A)))).
pose proof(YR5 h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb Lo Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Msg Apart))as Ready.
pose proof Bounds as(BL & LB & BA & AT & _).
pose proof(proj1 Order)as BK.
change(w2n hp<=scratchStart)in Top.
assert(W:forall addr,w2n kb+32<=w2n addr ->Yakq h bs tx log msg fence first addr ->memory y addr=memory h addr).
{ intros addr Past Mode.
assert(Small:w2n addr+8<=scratchStart).
{ destruct Mode as(more & p & len & (top & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound) & O & _ & Cell).
pose proof(proj2(proj2(Bound p len O)))as Limit;change(w2n top<=scratchStart)in Lim;unfold YA in Cell;lia. }
destruct(YSY h ev rec addr Fr Gap St Small)as(Clear & _ & Live).
exact(proj2(proj2(Ygv6 h y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M0 Hit)Ready(proj1(proj1 St))Fr Gap Key ltac:(lia)BL ltac:(lia)
(proj1 J)(proj2 J)K0 Order Floor St Body Good ltac:(lia)Past Clear Live Mode))). }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes start h y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_op_tstore,h) (proj1(path_mapped _ _ _ _ M0 Hit))eq_refl _ _ Body)
(fun more T=>proj1(proj1(Keep more T)))_ _ Cold Cache).
- intros more T p len addr O High Cell;pose proof(proj1 Cell).
apply W;[lia|exists more,p,len;split;[exact T|split;[exact O|split;[split;[right;lia|lia]|exact Cell]]]].
- intros world Name _ addr From To.
rewrite Gl in Name,Key.
pose proof(proj2(YbFT input ctxt s0 k a world kb D Site Name Key)).
apply W;[lia|exists owns,(n2w 88),(w2n bs+80-88);split;[exact(proj1 Reg)|split]].
+ apply Base;left;left;left;right;right;right;right;right;auto.
+ unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qc8o.

Module Qc8p.
Import QaE.
Import QgD.
Import QT QY QU.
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
Import QeD QajX QQC Qfq Qb8 Qan QaK Qap QTN QFC Qaj Qhk QhE QvG QQ QbZ Qbp Qab QFb QXQ Q8P Qai QJ Qag QafT QUk QW4 Qaa QaR QN Qaq QkW QacP QG Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qa5Z Qbl9 QYy Qu5 QaA QbC Qas QcU QcC QdZ QaCS QnF Qni QBl Qaz QfR Qcf QaV QdI Qac Qb8.

Import QbP0 Qa3q Qcc3 QrF Qaa7 Qov.

Import QdA QbS QcM3 QcM4 QP7 QEZ.

Theorem ordinary_self_dispatch input ctxt s0 k lower(pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ygo start Yz a ->mapped a ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n bo ->
(forall p len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
YbL start pre ->Yl a=Yl pre ->
Yau pre ->(forall ev,YD pre ev ->Ycx bs tx msg fence first pre ev) ->
eval a Yan=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->
let G:=QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start U P(out & Init & Reach)M Nib Sponge Pl Bounds Key Base Room
(ev & rec & tail & root & stack & X & Nest & _)Equal Links Target Fetch Call Time G Ga.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Ycz pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec 71 _ _(YEX 71(or_introl eq_refl))(YEW 71(or_introl eq_refl))Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
assert(St:Yaw h ev rec)by(change(Yaw(Yl h)ev rec);now rewrite E).
pose proof(Yb8 pre h E Links)as L.
pose proof Bounds as(_ & _ & BA & End & _).
assert(K:w2n(YE bs)+59<=w2n tx)by lia.
pose proof(Yu5 h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Yd8 h bs tx msg fence first _ owns(proj1(proj1 Gh))(fun p len R=>Base p len(or_introl R)))L K)as Ix.
destruct(ordinary_selfbalance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Base Room
input ctxt s0 k lower h y ev rec r D U P
(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Reach At)))Nib Sponge Pl Bounds K St Fr Gap Ix
(YfS bs tx msg fence first pre h ev E(Target ev(proj1(proj1 X))))
(conj L Gh)Body Good Low)as(Stack & _ & Post).
exact(conj(proj1 Stack)Post).
Qed.
End Qc8p.

Module QbdN.
Import QbPY QbPZ QaFX Qig.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qas QX0 QdI Qau QbC Qan Qaj QQ Qai Qdp QJ QMf QbdK Qa7t Qu5 QN QG Qaz QdZ.
Import QX1 Qah3 QaaF QaNC QaR6 QcU QaR Qaq QU Qb9 Qh5.
Import QT QcC.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.


Import QbHS Qa8L QrF QagA Qig Qcn Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Theorem ordinary_code_from_inputs input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->Ybt en log ->

Ygo start(Yh guestFn_create_finish)en ->
reached QG.entry_call start(Yh guestFn_create_finish)en ->w2n msg+176<=w2n packet ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop protected en.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut Links Live.
destruct Live as(Reg & Cold & Cache).
assert(J:YTp(Yh guestFn_create_finish))by(split;reflexivity).
pose proof(YGG input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut(conj Reg Links))as(New & _).
split;[exact New|].
destruct(history_publication_heap input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut Reg Links)as(Frame & Upper).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Mx.
refine(cache_after_reserved_writes start x y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)
Frame Upper _ Cold Cache).
intros world _(Front & _ & _ & nib & K & Bound)a Lo Hi.
assert(Order:Ya9 start a).
{ intros q Q;rewrite K in Q;injection Q as <-;lia. }
destruct Target as(key & region & Address & Tgt & Size & Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(Yp6 x bs tx msg fence first protected region(proj1 Reg)Tgt)as Tables.
assert(Query:Yb5 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)
by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:YA(n2w 88)(w2n bs+80-88)a).
{ unfold YA;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(Yb0L _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)wide start a M(Yad _ _ _ D)Root Prefix
(Base _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
(ex_intro _ _(ex_intro _ _(conj Prefix Cell)))_
x y hp len rv At(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables(proj2 Reg))Links)).
refine(YcZY _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a
(path_mapped _ _ _ _ M Root)Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(YcZX input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia)Order).
Qed.
End QbdN.

Module Qc8q.
Import Qqa.
Import QY Qcn Qa6Z QjJ Qih.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import Qni.
Import QaA Qf8 Qbx Qht QbM Qas QdU Qah QbSF QdI QdJ QaK Qba Qawa QGB QdL QQ Qab QcO QJ Qub QcU QakC QpP QOr Qbf QaG QN Qaq QG Qaz Qby QeY Qad Qahp QcC.
Open Scope N_scope.

Import QrF QaFX Qtf Qbxx Qj2 QdA QbE Qai Qig Qaa Qac QaQ Qbj QaE Qan Qae QU Qao.
Local Opaque evaluate Yi guestAst.

 
Lemma ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
(forall world hp,Yba start world ->Yo s hp ->w2n hp<=w2n Yy ->
(forall key,List.In key Yie ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
evaluate(Yz,s)=(None,t) ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
YbH bs tx log bo arr floor ->
let Live:=QrF.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub(BLg & LBo & BoArr & TxEnd & Low)Live(Reg & Cold & Cache).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(YFq s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).

pose proof Cache as(world & item & owner & size & _ & _ & _ & _ & Work & Place & CLive & _).
pose proof CLive as(h & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
pose proof Place as(lo & hi & _ & tab & _ & _ & _ & _ & Eq & Limit0 & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
destruct(Frame world hp Work H Max)as(Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yao _ _(proj1 ws_pointer_after_init)(Yz,s)(proj1 M)eq_refl _ _ Call)as Ws.
destruct(packet_interval start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet owns world H Stop Al
(conj(N.le_refl _)Max)Dom Byte(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))
Ws Name(fun a Bound End=>W a ltac:(lia)End)G Cold Cache)as(GroupT & ColdT & CacheT).
split;[split;[exact GroupT|]|exact(conj ColdT CacheT)].
assert(RowWords:forall items,YcS s hp owns items ->
forall a,YhQ bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r & b & len & R & Seg & C)]]];unfold YA in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(Yat9 s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).

destruct Ready as(Base & _ & Str & Ready0).
pose proof(Ycu s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
refine(YbEl s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)hp hp old fresh warm
M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yae false)ltac:(cbn;tauto))Dom Byte _ _).
+ intros a[C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(YmL _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(Yun s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YA in C;apply W;lia.
+ intros ix IxName Ready Start b len Seg a C.
pose proof(Yc1 s hp ix b len Ready Seg).
unfold YA in C;apply W;lia.
Qed.


Lemma ordinary_memory_dispatch input ctxt s0 k head pre s t lower v bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->reached driver head Yz s ->
QbE.driver_prefix head pre ->lower+1<=clock pre ->Yl s=Yl pre ->
YbL start pre ->Yce s ->Yl4 s v ->
eval s Yan=Some(ValWord(n2w v)) ->evaluate(Yz,s)=(None,t) ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
YbH bs tx log bo arr floor ->
let Live:=QrF.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank Stack Kind Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop
D M(Yn _ _ _ _ _ _ Root At)_ Call Sub Bounds R).
intros world hp(Front & _)H Lim.
destruct(Ya7f input ctxt s0 k head pre s t lower v hp D M U P Root At Prefix Cut Eq Bank H Lim Stack Kind Fetch Call)as(_ & Keys & W).
split;[exact Keys|intros;apply W;lia].
Qed.

Lemma ordinary_arithmetic_dispatch input ctxt s0 k s t op bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
Yce s ->YjQ op ->
eval s Yan=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
YbH bs tx log bo arr floor ->
let Live:=QrF.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M Site Stack Ar Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop
D M Site _ Call Sub Bounds R).
intros world hp(_ & _ & (digits & Ptr & Bound) & _)H Lim.
assert(Dig:Yho start world).
{ intros q Q;assert(q=digits)by exact(Yc7 _ digits q Ptr Q);subst q;exact Bound. }
destruct(YazI input ctxt s0 k s t op world D M Site Ar Fetch Call Dig Stack)as(_ & Keys & _ & _ & W).
split;[exact Keys|intros;apply W;change(w2n hp<=scratchStart)in Lim;lia].
Qed.
End Qc8q.

Module Qc8r.
Import Qf3.
Import QbM QdJ.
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

Import Qa5W QmO QaOL QakC QcU QcC Qeb QabO.
Import Qa90 QaJp.
Import Qnq QaEM Qas QaA Qqa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QME QcH QlV Qno Qtf Qos Qh0 QN9 Q3v QcX.
Import Parameters.


Import Qa95 Qax7 Qb9 Qh5.
Import Qbb4.

Import QQB QaYQ Qcls QdI QaK QrF Qig Qah Qao QcO Qbx QG.
Local Opaque evaluate Yi.
Lemma ordinary_blockhash start(s t:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first(other:word 64->N->Prop)packet stop:
mapped start ->reached QG.entry_call start Yz s ->
Yce s ->eval s Yan=Some(ValWord(n2w 64)) ->evaluate(Yz,s)=(None,t) ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->
YbH bs tx log bo arr floor ->
let Live:=QrF.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
Live s ->Live t.
Proof.
intros M0 Site(ev & rec & Fr & Small & Space & Stack)Fetch Call Sub Geo Live((More & Cat) &
(world & item & Gaps & Place & Cache & Journal & Group) &
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(Yauy start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Small Space Stack Bs ltac:(lia)Call)
as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->YZ s bs tx msg fence first X ->
Ybr t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)).
{ intros X Covered R.
exact(YeQI s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)
M(conj R Cat) (fun b len B=>Covered _ _(Sub b len B))Geo Keys Dom Byte W). }
split;[exact(Transfer other(fun _ _ O=>O)More)|].
assert(Frame:forall X,YZ s bs tx msg fence first X ->
YZ t bs tx msg fence first X).
{ intros X RT.
pose proof(YhY s bs tx msg fence first other X More RT)as Both.
exact(Yd4 t bs tx msg fence first _ X(fun _ _ O=>or_intror O)
(proj1(Transfer _(fun _ _ O=>or_introl O)Both))). }
pose proof Cache as(h & Ptr & _ & _ & Low & Old).
pose proof(Yc7 s hp h H Ptr)as ->.
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
pose proof Old as(_ & (_ & Slot) & _ & Fit & Ready).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:Yb7 t world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Fit).
intros;apply W;unfold YNi;lia. }
assert(New:YaA t world item).
{ assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yao _ _(proj1 ws_pointer_after_init)(Yz,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low
(Yh4 s t hp hp world item Old(N.le_refl _)Ws Dom Byte _))))).
intros b len a Reg C;unfold YA in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold YNi;lia.
- pose proof(Yc1 s hp item b len Ready Seg).
pose proof(Gap b len Seg);destruct Geo as(Bl & Lb & Ba & _).
apply W;unfold YNi;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qc8r.

Module Qc8s.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import Qni.
Import QaA Qf8 Qbx Qht QbM Qas QdU Qah QbSF QdI QdJ QaK Qba Qawa QGB QdL QQ Qab QcO QJ Qub QcU QakC QpP QOr Qbf QaG QN Qaq QG Qaz Qby QeY Qad Qahp QcC.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Qf3.
Import QbM QdJ.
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

Import Qa5W QmO QaOL QakC QcU QcC Qeb QabO.
Import Qa90 QaJp.
Import Qnq QaEM Qas QaA Qqa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QME QcH QlV Qno Qtf Qos Qh0 QN9 Q3v QcX.
Import Parameters.


Import Qa95 Qax7 Qb9 Qh5.
Import Qbb4.

Import QQB QaYQ Qcls QdI QaK QrF Qig Qah Qao QcO Qbx QG.
Local Opaque evaluate Yi.

Import QbTR.
Theorem ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
(forall hp,Yo s hp ->w2n hp<=scratchStart ->Yce s ->Yce t /\
(forall key,List.In key Yie ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a) ->
w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(Yz,s)=(None,t) ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
Ybr s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
Yce s ->Ybr t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros D start M0 Site Frame Call Sub End(_ & _ & _ & TxEnd & Low)Reg Stack.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(YFq s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YE bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply YlI;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
assert(RowWords:forall items,YcS s hp owns items ->
forall a,YhQ bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r & b & len & R & Seg & C)]]];unfold YA in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(Yat9 s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YS in Far.
destruct Ready as(Base & _ & Str & Ready0).
pose proof(Ycu s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(YyX s bs tx msg fence first hp owns G H)as(os & fs & ws & _ & _ & _ & Group & Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(YbEl s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yae false)ltac:(cbn;tauto))Dom Byte _ _).
+ intros a[C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(YmL _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(Yun s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YA in C;apply W;lia.
+ intros ix Name Ready Start b len Seg a C.
pose proof(Yc1 s hp ix b len Ready Seg).
unfold YA in C;apply W;lia.
Qed.

Lemma ordinary_tload input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first(other:word 64->N->Prop)packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
Yce s ->eval s Yan=Some(ValWord(n2w 92)) ->evaluate(Yz,s)=(None,t) ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->
w2n(YE bs)+64<=w2n bo ->YbH bs tx log bo arr floor ->
let Live:=QrF.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
Live s ->Live t.
Proof.
intros D start M0 Site(ev & rec & Fr & Small & Space & Stack)Fetch Call Sub KeyBo Geo Live((More & Cat) &
(world & item & Gaps & Place & Cache & Journal & Group) &
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(w2n hp<=scratchStart)in Max.

pose proof Geo as(Bl & Lb & Ba & TxEnd & Floor).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply YlI;change(w2n bs<=scratchStart);lia).
destruct(YJf input ctxt s0 k s D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(Y4B input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Small Space Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1 & Keys & W).


pose proof Cache as(_ & _ & _ & _ & _ & World & _).
pose proof(proj2(YbFT input ctxt s0 k s world kb D Site World Key))as BeforeWorld.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->YZ s bs tx msg fence first X ->
Ybr t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)).
{ intros X Covered R.

refine(ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)
D M0 Site _ Call(fun b len B=>Covered _ _(Sub b len B))ltac:(lia)Geo(conj R Cat)
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Space Stack)))))).
intros top Top Bound _;split;[exists ev,rec;exact(conj Fr(conj Small(conj Space St1)))|split;[exact Keys|]].
intros a X0 Y Z;apply W;[unfold YRg;lia|lia]. }
split;[exact(Transfer other(fun _ _ O=>O)More)|].
assert(Frame:forall X,YZ s bs tx msg fence first X ->
YZ t bs tx msg fence first X).
{ intros X RT.
pose proof(YhY s bs tx msg fence first other X More RT)as Both.
exact(Yd4 t bs tx msg fence first _ X(fun _ _ O=>or_intror O)
(proj1(Transfer _(fun _ _ O=>or_introl O)Both))). }
pose proof Cache as(h & Ptr & _ & _ & Low & Old).
pose proof(Yc7 s hp h H Ptr)as ->.
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
pose proof Old as(_ & (_ & Slot) & _ & Fit & Ready).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:Yb7 t world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Fit).
intros;apply W;unfold YRg;lia. }
assert(New:YaA t world item).
{ assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yao _ _(proj1 ws_pointer_after_init)(Yz,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low
(Yh4 s t hp hp world item Old(N.le_refl _)Ws Dom Byte _))))).
intros b len a Reg C;unfold YA in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold YRg;lia.
- pose proof(Yc1 s hp item b len Ready Seg).
pose proof(Gap b len Seg).
apply W;unfold YRg;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qc8s.

Module Qc8t.
Import QcMU Qnb.
Import Qcc1 QbZl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QatA QnJ Q8y QT QU Qdu Qdi Qa1 Qbj Qca Qc6 QbE Qa5 QQ QaQ Qcy Qab QaH QaC QbrK QJ Qac QN Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QdA QiS QnF QbUj QbG6 Qdu Qh8 Qep Qhq Q59 QG Qaa.
Import SourceSemantics Parameters.


Import QKt Qjy Qcz Qb8 Qp2 QcO Qcf QaE Qya Qai Qcme.


Import Qcw3 QaXe QY QaV.
Lemma YhhZ input ctxt s0 k cut head(mid ep b en z:state 64 HostMemory.HostMemory)r L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
Yvc start cut ->mapped head ->reached QG.entry_call start driver head ->
reached driver head Ybv mid ->Ya mid(strlit "done")(n2w 1) ->
evaluate(Ybv,mid)=(None,b) ->cut+1<=clock b ->
Ydx L head mid cut ->
(forall u,live_history L head u ->Yal Yap u=true ->cut+1<=clock u ->YbL start u) ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->evaluate(YfB,ep)=(None,b) ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
evaluate(Qcz.finish_body,en)=(r,z) ->
reached Ybv mid YfB ep ->reached YfB ep Qcz.finish_body en ->cut+1<=clock z ->
Yce z /\exists child rec parent prev,ordinary_parent_layout en child rec parent prev.

Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body Path Visit End.
exact(YhhW input ctxt s0 k cut head mid ep b en z r L D Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body).
Qed.
End Qc8t.

Module Qc8u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QatA QnJ Q8y QT QU Qdu Qdi Qa1 Qbj Qca Qc6 QbE Qa5 QQ QaQ Qcy Qab QaH QaC QbrK QJ Qac QN Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QdA Qkc Qb8 Qet QjL QiS Qcw Qh8 Qep Qdu Qag QbG6.


Import QiH Q5I.
Lemma YgWz {F}(head mid ep b last:state 64 F)rv:
mapped head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head Ybv mid ->evaluate(Ybv,mid)=(None,b) ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->evaluate(YfB,ep)=(None,b) ->
clock last+1<=clock b.
Proof.
intros M Driver Hit Run Epi Arm.
destruct(Yc3N head mid(proj1 M)Hit)as(x & Past & On & Sel).
set(z:=YcP(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YU,dec_clock x)=(None,z)).
{ unfold z.
change YU with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Ygf Ybv)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(Ygf,?st)]=>change(evaluate(Ygf,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
pose proof(YeV(strlit "go") (Ygf,Ya2(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeV(strlit "go") (Qep.epilogue_call,mid)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeV(strlit "go") (YfB,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.

assert(G:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold z,YcP;cbn[set_locals locals];rewrite Ya8p;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(YgK(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval z Yap=eval x Yap)by(unfold Yap;cbn[eval];now rewrite G).

destruct(YeF _ On)as(w & Test & NZ & Cl).
assert(Path:reached driver head Ycc z).
{ eapply reached_child;[exact(Ycf head x Past)|apply(while_next_run _ _ _ w None z Test NZ Cl Step(or_introl eq_refl))]. }
rewrite Test in Guard.
assert(Pos:clock z<>0).
{ intro Zero.
assert(Timeout:evaluate(Ycc,z)=(Some panSem.TimeOut,empty_locals z)).
{ unfold Ycc;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
cbn[negb];rewrite Zero;reflexivity. }
pose proof(YgMk _ _ _ _ Path _ Timeout)as No;rewrite Driver in No;discriminate. }
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ w Guard NZ Pos))as Next.
pose proof(YBe _ _ _ _ Next)as Bound.
destruct(evaluate(YU,dec_clock z))as[r t]eqn:It;rewrite Driver in Bound;cbn[snd]in Bound.
pose proof(evaluate_clock _ _ _ _ It)as Time;change(clock t<=clock z-1)in Time.
change(clock last+1<=clock z);lia.
Qed.
End Qc8u.

Module QcM5.
Import Qazt QdI Qas QaA QbC.
Import QcM1 Qcc1 Qya.
Import Qao.
Import QU QN.
Import QaK Qa1 QJ Qab.
Import QfF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD Qah Qadz Qoc QbF QaE QQ QaQ QaH QcO Qac QnF QAv Qni Qady QcU Qic QqQ QN Qay Qad Qbo QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Import HostMemory.
Import Qaa7 Qtf QrF Qig QMb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ0.
Import Qep QaPc QyC QiR Qh8 QIh Qaya QcQ Qlv.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import QgD Qh8 QT QlI QeO QzF Qcz QaV QQ Qab QaC QcO QJ Qac QnF QblX Qni QcU Qic QN QBO Qav QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa1o.
Import Qa3q Qcz Qap QaE QbK.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Lemma ordinary_cached_catch(s t:S):
mapped s ->evaluate(Ywz,s)=(None,t) ->G s ->Yce s ->G t.
Proof.
intros Ms Run Gs(ev & rec & Fr & Low & Gap & Ez & Cz & Bz & Sz).
destruct(YbI _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YahN _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Me:mapped en)by exact Ms.
destruct(move s en eq_refl Gs)as(Re & Cold & Cache).
apply(move u(set_locals(locals s)u)eq_refl).
destruct(YsT en u ev rec err rv Me Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en u hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+ refine(YgJ en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(packet_cache_open start en u hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame
(Yao _ _(proj1 ws_pointer_after_init) (Ymd,en) (proj1 Me)eq_refl _ _ Body)Cold Cache).
Qed.

Definition ordinary_finish_body(ep:S):=
forall en r z,reached YfB ep finish_body en ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yl en=Yl ep ->
evaluate(finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->G z /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce z).

Definition ordinary_finish_sites(ep:S):=
forall en r z,reached YfB ep finish_body en ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yl en=Yl ep ->
evaluate(finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->
((exists kid rec parent prev,ordinary_parent_layout en kid rec parent prev /\
ordinary_row_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) \/
(Ybd en /\
(exists kid rec parent,YD en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\YG kid /\YG parent) /\
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en)) /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce z).

Lemma ordinary_body_from_sites(ep:S):
(forall b k,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
YbH bs tx log bo arr floor ->
mapped ep ->ordinary_finish_sites ep ->ordinary_finish_body ep.
Proof.
intros Base Bounds M Sites en r z Hit Edge Eq Run Flow Cut Ge.
destruct(Sites en r z Hit Edge Eq Run Flow Cut Ge)as(Site & Raised).
split;[|exact Raised].
pose proof(path_mapped _ _ _ _ M Hit)as Men.
assert(Ready:Ybd en /\
(exists kid rec parent,YD en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\YG kid /\YG parent) /\
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en).
{ destruct Site as[(kid & rec & parent & prev & Layout & Rows)|Direct];[|exact Direct].
pose proof Layout as((rd & cp & hp & ew & base & sp & cap & fp & _ & _ & Ac & Cur & Par & _ & Fc & Fp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ew & _) & _).
split;[exists ew;exact Ew|split].
- exists kid,rec,parent;auto.
- exact(ordinary_writers_from_rows start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
en kid rec parent prev Base Bounds Room Layout Rows). }
destruct Ready as(Empty & Frames & Calls).
exact(ordinary_finish_effects start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room en z r Men Empty Frames
(ordinary_writers_from_heavy start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room en Men Empty Frames Calls)Run Flow Cut Ge).
Qed.
Lemma ordinary_child_arm ep t:
mapped ep ->evaluate(YfB,ep)=(None,t) ->lower<=clock t ->
G ep ->ordinary_finish_body ep ->G t.
Proof.
intros M Arm Cut Gp Body.
destruct(YaR0 _ _ _ _ _ _ _ _(reached_root YfB ep)Arm)as(v & u & [= <-] & Invoke & Run & ->).
destruct(YcZb _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en & Here & Edge & Entry & Out).
change(Yl en=Yl ep)in Entry.
assert(Ge:G en).
{ exact(move ep en Entry Gp). }
change(lower<=clock u)in Cut.
destruct Out as[(rv & z & Ret & Exit & Time)|(exn & z & Throw & (h & last & Caught & H & Err & Hand & End) & Time)].
- exact(move z(YcP ep u(strlit "err2"))Exit(proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)Ge))).
- apply(move last(YcP ep u(strlit "err2"))End).
destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia)Ge)as(Gz & Stack).
exact(ordinary_cached_catch h last(path_mapped _ _ _ _ M Caught)Hand
(move z h H Gz) (registered_stack_frame z h H(Stack exn eq_refl))).
Qed.
End Driver.
End QcM5.

Module Qc8v.
Import Qnb Qc8t.

Import Qcc1 QbZl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QatA QnJ Q8y QT QU Qdu Qdi Qa1 Qbj Qca Qc6 QbE Qa5 QQ QaQ Qcy Qab QaH QaC QbrK QJ Qac QN Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QdA QiS QnF QbUj QbG6 Qdu Qh8 Qep Qhq Q59 QG Qaa.
Import SourceSemantics Parameters.


Import QKt Qjy Qcz Qb8 Qp2 QcO Qcf QaE Qya Qai Qcme.


Import Qcw3 QaXe QY QaV.

Import Qc8u QcM5 QrF QiH.
Section Driver.
Variables(bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G start:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma ordinary_returning_sites input ctxt s0 k cut head(mid ep b last:state 64 HostMemory.HostMemory)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
Yvc start cut ->mapped head ->reached QG.entry_call start driver head ->
evaluate(driver,head)=(Some(panSem.Return rv),last) ->cut<=clock last ->
reached driver head Ybv mid ->Ya mid(strlit "done")(n2w 1) ->
evaluate(Ybv,mid)=(None,b) ->Ydx(G start)head mid cut ->
(forall u,live_history(G start)head u ->Yal Yap u=true ->cut+1<=clock u ->YbL start u) ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->evaluate(YfB,ep)=(None,b) ->
reached Ybv mid YfB ep ->
(forall en r z,reached YfB ep Qcz.finish_body en ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
Yl en=Yl ep ->evaluate(Qcz.finish_body,en)=(r,z) ->
Yaf r ->cut+1<=clock z ->G start en ->Yce z ->
forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->
ordinary_row_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) ->
ordinary_finish_sites start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep.
Proof.
intros D start Layout U P Clean M Root Driver Time Hit Done Run Origin Heads Epi Arm Path Rows en r z Visit Edge Frame Body Exit Low Live.
pose proof(YgWz head mid ep b last rv M Driver Hit Run Epi Arm)as Extra.
pose proof(YBe _ _ _ _ Visit)as End;rewrite Arm,Body in End;cbn[snd]in End.
destruct(YhhZ input ctxt s0 k cut head mid ep b en z r(G start)D Layout U P Clean M Root Hit Done Run
ltac:(lia)Origin Heads Epi Arm Edge Body Path Visit ltac:(lia))as(Stack & child & rec & parent & prev & Facts).
split;[left|intros;exact Stack].
exists child,rec,parent,prev;split;[exact Facts|exact(Rows en r z Visit Edge Frame Body Exit ltac:(lia)Live Stack child rec parent prev Facts)].
Qed.
End Driver.
End Qc8v.

Module Qa7v.
Import Qb5j Qmz Qmk QmO QcL Qau Qc6 Qp8 QaR5.
Import Qcw9 Qs3 Qaa7.
Import Qk4.
Import Qa52 QAa Qgd.
Import QaKo Qb8 Qsq Qap.
Import Qc8m Qgj Qht Qae.
Import Qc8o.
Import Qcc4.
Import Qc8p QeD.
Import QbdN Qu5 QdZ Qan.
Import Qaa.
Import Qc8q Qc8r Qc8s QjJ Qho Qj2 BBCopy QmK Qaz.
Import QaXe.
Import Qc8v Qcc1 Qec Qai QdA Qbj Qa5 QaV Qh8.
Import SourceSemantics.
Import Qazt QdI Qas QaA QbC.
Import QbdM Qi0.
Import QcM5.
Import Qao.
Import QU QN.
Import QaK Qa1 QJ Qab.
Import QfF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD Qah Qadz Qoc QbF QaE QQ QaQ QaH QcO Qac QnF QAv Qni Qady QcU Qic QqQ QN Qay Qad Qbo QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Import HostMemory.
Import Qaa7 Qtf QrF Qig QMb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ0.
Import Qep QaPc QyC QiR Qh8 QIh Qaya QcQ Qlv.
Import QaA QgD Qas QT QdI QbC QQO QG7 QuV QQ Qab Qd7 Qao QJ Qgp QaIY QaXc Qa0q QsC Qabi QcU Qic QN Qam Qak6 QcC.
Open Scope N_scope.

Import alignment.
Import QbiG Qafm QaRm QaFq.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_inputs(s:S) :=
(forall u,live_history G s u ->Yal Yap u=true ->lower+1<=clock u ->YbL start u) /\
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->Ydx G s a lower ->G a ->
(forall q args x ls rt v z,reached Qep.epilogue_call a q x ->
YJ q(strlit "state_restore")args ->
QJ.entry_call x(strlit "state_restore")args(Yh guestFn_state_restore)ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(Yh guestFn_state_restore,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->Yl call=Yl a ->G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
((Yau a /\Yx0 a dir(w2n tx) /\
exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) \/
(Yau call /\Yx0 call dir(w2n tx) /\cache_journal_clear call bs arr tx log /\
exists address,YjE call bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)))) /\
(forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->reached Ybv a YfB ep ->
evaluate(YfB,ep)=(None,b) ->G ep ->
(forall en r z,reached YfB ep Qcz.finish_body en ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
Yl en=Yl ep ->evaluate(Qcz.finish_body,en)=(r,z) ->
Yaf r ->lower+1<=clock z ->G en ->Yce z ->
forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->
ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(fun _=>True)en))) /\
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->Yce a ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->
Ydx G s a lower ->G a ->
Ywf G s a b lower ->
forall pre,QbE.driver_prefix s pre ->live_history G s pre ->Yal Yap pre=true ->
lower+1+1<=clock pre ->Yl a=Yl pre ->
(List.In(w2n op)Yfi ->
ordinary_storage_entry start s pre bs pl rows n bo arr tx log buf dir msg fence first owns G) /\
((w2n op=60 \/List.In(w2n op)YmA \/List.In(w2n op)Yaa5) ->Y6c pre)).

Lemma ordinary_cache_from_inputs(s:S)input ctxt s0 k last rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
Ygo start driver s ->(forall p x,reached driver s p x ->Ybt x log) ->
mapped start ->Yb3 start lower ->reached QG.entry_call start driver s ->
evaluate(driver,s)=(Some(panSem.Return rv),last) ->lower<=clock last ->
mapped s ->(forall b k,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
w2n(YE bs)+64<=w2n log ->w2n(YE bs)+64<=w2n bo ->YbH bs tx log bo arr floor ->ordinary_cache_inputs s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros Decl Eq U P Nib Sponge Pl Out Names M0 Seeds Root Driver TimeLast M Base KeyLog KeyBo Bounds(Heads & Branches & Other).
destruct(Seeds lower(N.le_refl _))as(_ & _ & _ & _ & (_ & _ & DestructReady & _ & _ & StoreReady & _) & Launch & Layout & Clean).
assert(U1:YC QG.entry_call start(lower+1)).
{ intros p st f args body ls sh Full Hit Here Enter Tick;exact(U p st f args body ls sh Full Hit Here Enter ltac:(lia)). }
assert(P1:YB QG.entry_call start(lower+1)).
{ intros tag st scratch frame Hit Tick;exact(P tag st scratch frame Hit ltac:(lia)). }
apply(ordinary_cache_split start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s M).
split.
2:{ intros a b op At Fetch No Body Cut Edge Origin Ga.
pose proof Origin as(pre & Past & On & Time & Same & Hist).
pose proof(Yeb3 start pre a(Heads pre Hist On Time)(eq_sym Same))as Stack.
assert(NP:~Yer a op)by(intro Test;exact(No(conj Test Stack))).
subst start.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(classic(YjQ op))as[Ar|NotAr].
{ exact(ordinary_arithmetic_dispatch input ctxt s0 k a b op bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Ar Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(ordinary_blockhash _ a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
M0 Site Stack Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(ordinary_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Fetch Body(fun x len X=>Base x len(or_introl X))KeyBo Bounds Ga). }
pose proof(Yabd a op NotAr Hash Temp NP)as Cases.
pose proof(YgWE _ s a b lower Edge)as High.
pose proof Edge as(q & pc & Prefix & History & OnQ & Iter & Again & Extra & SameQ & Pc & NC).
assert(EqQ:Yl a=Yl q)by(rewrite SameQ;reflexivity).
assert(HQ:lower+1+1<=clock q).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Bound;change(clock b<=clock q-1)in Bound;lia. }
assert(TimeQ:lower+1<=clock q)by lia.
destruct(Other a b op At Fetch NP Stack Body Cut Origin Ga Edge q Prefix History OnQ HQ EqQ)as(Entry & Meter).
pose proof(fun H=>YFs _ a q(proj1 M0)Site EqQ(Meter H))as Metered.
destruct(classic(List.In(w2n op)Yfi))as[Writer|Reader].
{ pose proof(Entry Writer)as PreData.
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a q(eq_sym EqQ)Ga)as Pre.
pose proof PreData as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof(YMX q _ _ _ _ _ Incl Cover)as Covered.
pose proof(Ygvp _ s q bs pl rows n bo arr tx log buf dir msg fence first owns _
Prefix Pre Active Query(proj1(proj1 Pre))Covered)as(Self & Balance).
assert(AtLog:ordinary_log_entry(set_clock k s0)q bs tx msg fence first dir).
{ pose proof Active as(_ & (Full & Pack & Owner & _) & _).
pose proof(YlZ _ q Ycc lower M0(Qau.Yad guestAst _ s0 Decl)U P eq_refl
(Yn _ _ _ _ _ _ Root(Ycf s q Prefix))ltac:(lia))as Arena.
refine(conj(proj1 Self)(conj Full(conj Pack(conj Owner(conj Arena(conj(Y21 _ _ _ _ _ Covered)_)))))).
intros ev rec tail Chain.
exact(proj1(proj2(proj2(Storage ev rec tail Chain)))
(proj2(proj1(Yir _ q bs tx msg fence first Full Pack Owner))ev rec tail Chain)). }
destruct(N.eq_dec(w2n op)71)as[IsSelf|OtherByte].
{ destruct(Self)as(Links & Target).
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsSelf in Fetch.
destruct Out as(out & Init & Head).
exact(ordinary_self_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room(Heads q History OnQ TimeQ)EqQ Links Target Fetch Body Cut Ga). }
destruct(classic(w2n op=60 \/(w2n op=49 \/w2n op=63 \/w2n op=59)))as[IsBalance|NotBalance].
{ destruct Out as(out & Init & Head).
exact(ordinary_balance_dispatch input ctxt s0 k lower q a b(w2n op)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room EqQ Balance(Heads q History OnQ TimeQ) (fun Eq=>proj1(Metered(or_introl Eq)))IsBalance Fetch Body Cut Ga). }
destruct(N.eq_dec(w2n op)93)as[TempStore|NotTempStore].
{ change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite TempStore in Fetch.
exact(ordinary_tstore_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl M0 Site Bounds KeyLog(Names _ _ At)Base Room EqQ(proj1 Self)
(Heads q History OnQ TimeQ)Fetch Body Cut Ga). }
destruct(classic(List.In(w2n op)YmA))as[IsLog|NotLog].
{ pose proof(proj1(Metered(or_intror(or_introl IsLog))))as Ready.
assert(BK:w2n bs+80<=w2n(YE bs)).
{ pose proof(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
apply YlI;lia. }
exact(ordinary_log_dispatch _ q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op lower
M0 Site IsLog EqQ(Heads q History OnQ TimeQ)AtLog Ready Stack Owned Room BK Fetch Body Cut Ga). }
assert(IsStorage:(w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)Ynv).
{ destruct(classic(w2n op=84 \/w2n op=85 \/w2n op=255))as[Is|Outside];[now left|right].
refine(YcuM _ Writer _ NotLog _);[|tauto].
unfold YaLc;cbn[List.In];intuition congruence. }
pose proof(Yanj _ s a b _ lower op 85(Ywo(lower+1))Root Heads StoreReady
Edge At Fetch NP Writer Body)as Writes.
pose proof(Yanj _ s a b _ lower op 255 Yvt Root Heads DestructReady
Edge At Fetch NP Writer Body)as Fields.
destruct Out as(out & Init & Head).
refine(ordinary_storage_dispatch input ctxt s0 k(lower+1)s q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op
Decl M0 Site U1 P1(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Head At)))Nib Sponge Pl Bounds KeyLog Base Room
Prefix OnQ HQ EqQ Stack IsStorage _ Writes Fields Fetch Body High PreData Ga).
intros Byte Tables Linked.
refine(YgvA input ctxt s0 k lower s q a b bs pl rows n bo arr tx log buf msg fence first owns _ op
Decl Root U1 P1 Query Launch(fun p len R=>Base p len(or_introl R))Prefix OnQ _ Pre Active Storage
Site Fetch Body NP Writer Byte(proj1(proj1 Pre))Tables Linked).
exists pc;refine(conj Iter(conj Again(conj _(conj SameQ(conj Pc NC)))));lia. }
assert(Kind:Yl4 a(w2n op)).
{ unfold Yl4.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(Metered(or_intror(or_intror Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
exact(ordinary_memory_dispatch input ctxt s0 k s pre a b lower(w2n op)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 U P Root At Past Time Same(Heads pre Hist On Time)Stack Kind Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
intros a b At D E Cut Origin Ga.
destruct(Branches a b At D E Cut Origin Ga)as(Replay & Child).
split.
2:{ intros ep Epi Kind Path Arm Ge.
pose proof(Child ep Epi Kind Path Arm Ge)as Rows.
assert(Sites:ordinary_finish_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep).
{ subst start.
refine(ordinary_returning_sites bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower
s a ep b last rv Decl Layout U1 P1 Clean M Root Driver TimeLast At D E Origin Heads Epi Arm Path _).
intros en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as Here.
refine(ordinary_rows_resolve(set_clock k s0)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns _ en
(path_mapped _ _ _ _ M Here) (Rows en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts)_).
intros call Reach _.
pose proof(Yn _ _ _ _ _ _ Here Reach)as Site.
destruct Out as(out & Init & Head).
pose proof Bounds as(BL & LB & BA & AT & AF).
exact(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P Nib Sponge Pl ltac:(lia)ltac:(lia)Base ltac:(lia)Bounds(Names _ _ Site)
(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Head Site)))
(Yn _ _ _ _ _ _ Root Site)Room). }
exact(ordinary_child_arm start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep b(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Path)Arm Cut Ge
(ordinary_body_from_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep
Base Bounds
(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Path)Sites)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same Gc.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At) (Yn _ _ _ _ _ _(YdsN a D)Hit))as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
refine(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Room call z v Ms Base Bounds Ev Gc _).
intro Ne.
destruct(Replay q args x ls rt v z Hit Here Enter Ev Time Same Gc Ne)as[(L & Lim & frames & Head)|Direct];[|exact Direct].
exact(Yct4 a call bs pl rows n bo arr tx log buf msg fence first frames dir Same L Lim Head).
Qed.
End Driver.
End Qa7v.

Module Qc8w.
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
Import QaA QgD Qpa QTz Qas QY Qh8 Qep QU QdI Qjq Qcz QiR QcW Qa1 Qbj Qcc QaV Qa5 QQ QaQ Qab QcO QJ Qac QaGD QaaV QmO QaHE QnF QsC QauK QjU QiS QaTZ Qje Qi0 QcU Qaa QN Qaq QcC.
Import QaR6 QaNC QG Qan QbC.
Import QaaF.
Import Q6i Q4w QeX QjA Qap.
Import QMf Q2r QaW Qb9 QaR Qae Qbo QaE QT.
Import QaFV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Import QdA QtY Q5v.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Lemma YgvM(start x a ep en z:state 64 HostMemory.HostMemory)r lower:
mapped x ->mapped en ->YbL start x ->
payment_packet start bs tx msg fence first x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
Yau x ->YbH bs tx log bo arr floor ->
Yl a=Yl x ->evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->YjD x en ->
Yag2 en bs tx msg fence first ->G en ->
owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(history_setter_heap bs arr tx msg fence first) ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower YpY ->
Yanm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower.
Proof.
intros Mx Me Bank Packet Storage Links Geo Same Epi Kind Entry High Frames Gn Owned Room Cover Run Flow Time Heap Cells.
destruct(YWR start x ep en Bank Kind Entry High)
as(child & rec & parent & prev & kind & pm & rest & Chain & _).
pose proof(Storage child rec _ Chain)as Head.
refine(YcTB start x a ep en z child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r
Frames(proj2 Gn)Mx Bank Chain Packet Links Geo Head Same Epi Entry
Me
(proj1(proj1 Gn))Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
assert(Gu:G u).
{ refine(conj(YgJ en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me(proj1 Gn)Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(YaN _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
destruct(Heap u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move & Keep).
pose proof(Cells u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->YZw u w).
{ intros w Bound.
destruct Bank as(ev & slot & tail & root & stack & Ex & _).
destruct(proj1 Ex)as(_ & _ & _ & base & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & _).
destruct Cursor as(sp & Ptr & Limit0).
rewrite(proj1(proj2 High))in Ptr by(cbn;tauto).
rewrite S0 in Ptr;injection Ptr as <-.
exists fp,top;split;[rewrite FpStep,(proj1(proj2 High))by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High))by(cbn;tauto);exact S0|lia]. }
split;[intros w Bound _;exact(proj2(Preserve w ltac:(lia)(Order w Bound)))|].
split;[exact(proj1(Preserve rec LowRec(Order rec(N.le_refl _))))|split].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p q I base size Rel w Cell.
destruct Reserve as(O & R & Seg).
destruct(Seg p q I base size Rel)as(Held & Above).
refine(Keep O(Pass O R)base size w Held _ Cell).
destruct Geo as(_ & _ & _ & Tx & _).
destruct R as(h & os & fs & ws0 & _ & _ & _ & _ & TF & FM & _);lia.
Qed.
End Driver.
End Qc8w.

Module Qc8x.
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
Import QaA Qku QzZ QaG2 QaTh Qa5L QdA Qas QY Qep QU QdI Qfq Qjq Qcz QcW Qap Qf7 Qcc QaE QaV QQ QbS QwM QJ Qac QaaV QcMt QtY Qmz QaTZ QbgM QaUK Q4w QaRk Q59 QZ6 Qi0 QxF QeX QaR QN Qbh QuE QnQ QcC Qae.
Import QXP QdX.
Import QTz Qpa QiR Qje QaDB Qf3 QcH QjA QoU Qya.
Import HostMemory.
Open Scope N_scope.
Import ListNotations.
Import Q06.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Lemma YgBq(start x ep en:S)bs pl rows n bo arr tx log buf msg fence first child rec parent prev:
YbL start x ->eval ep Yky=Some(ValWord(n2w 0)) ->
Yl en=Yl ep ->YjD x en ->
payment_packet start bs tx msg fence first x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
YDX en child rec parent prev ->
(forall w q,YaA x w q ->YaA en w q) ->
forall mid:S,(forall a,w2n child+280<=w2n a ->memory mid a=memory en a) ->
(forall w q,YaA mid w q ->YaA en w q) ->
forall previous,YYf msg mid[(parent,previous)].
Proof.
intros Bank Kind Entry High(Full & Floor & Own & Order)Storage Facts Carry mid Words Back previous.
destruct(YWR start x ep en Bank Kind Entry High)
as(kid & slot & pr & last & tag & pm & tail & Chain & _ & _ & _ & _ & _ & Ahead & Fr & _ & Child & Key & Saved & _).
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Kid & K & S0 & _).
unfold YD in Child;rewrite Kid in Child;injection Child as <-.
rewrite K in Key;injection Key as <-;rewrite S0 in Saved;injection Saved as <-.
destruct(Storage child rec _ Chain)as((ws & item & _ & _ & Cache & _) & _ & Gap & _).
pose proof(proj2(proj1(Yir start x bs tx msg fence first Full Floor Own))child rec _ Chain)as All.
destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent last(or_introl eq_refl))as Before.
intros w q Curr p r[Eq|[]]b len Alloc;injection Eq as <- <-.
destruct(live_cache_unique en ws item w q(Carry ws item Cache) (Back w q Curr))as[-> ->].
refine(Gap All ws item Cache parent last(or_intror(or_introl eq_refl))b len _).
refine(Y6a x mid parent last Fr Before _ b len Alloc).
intros a A Low.
destruct Cache as(hp & H & _).
destruct(Ydgu x parent last hp a(Yev x parent last Before)Fr H A)as[Low0|[Older _]];[lia|].
exact(eq_trans(Words a ltac:(lia))(proj1 High a Low)).
Qed.
End Qc8x.

Module QaAV.
Import QaJp.
Import Qc76 QdIX Qus Qbl8 QPb Qano Qa3.
Import QdI3 QaGD QcMw Qlc QauK Qcj QgD Qya.
Import Qa7v Qcc.
Import Qb5j Qmz Qmk QmO QcL Qau Qc6 Qp8 QaR5.
Import Qcw9 Qs3 Qaa7.
Import Qk4.
Import Qa52 QAa Qgd.
Import QaKo Qb8 Qsq Qap.
Import Qc8m Qgj Qht Qae.
Import Qc8o.
Import Qcc4.
Import Qc8p QeD.
Import QbdN Qu5 QdZ Qan.
Import Qaa.
Import Qc8q Qc8r Qc8s QjJ Qho Qj2 BBCopy QmK Qaz.
Import QaXe.
Import Qc8v Qcc1 Qec Qai QdA Qbj Qa5 QaV Qh8.
Import SourceSemantics.
Import Qazt QdI Qas QaA QbC.
Import QbdM Qi0.
Import QcM5.
Import Qao.
Import QU QN.
Import QaK Qa1 QJ Qab.
Import QfF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD Qah Qadz Qoc QbF QaE QQ QaQ QaH QcO Qac QnF QAv Qni Qady QcU Qic QqQ QN Qay Qad Qbo QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Import HostMemory.
Import Qaa7 Qtf QrF Qig QMb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ0.
Import Qep QaPc QyC QiR Qh8 QIh Qaya QcQ Qlv.
Import QaA QgD Qas QT QdI QbC QQO QG7 QuV QQ Qab Qd7 Qao QJ Qgp QaIY QaXc Qa0q QsC Qabi QcU Qic QN Qam Qak6 QcC.
Open Scope N_scope.

Import alignment.
Import QbiG Qafm QaRm QaFq.
Import Q5v QaFV Qpa.
Import Qaz.
Import Qc8w QaaV.
Import Qc8x Qbsl QcH.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

 
Definition ordinary_head_inputs(s:S) :=
(forall u,live_history G s u ->Yal Yap u=true ->lower+1<=clock u ->
ordinary_storage_entry start s u bs pl rows n bo arr tx log buf dir msg fence first owns G) /\
YjL s(lower+1)G.

Lemma ordinary_head_adapter s:mapped s ->YbH bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
(forall en,reached driver s Qcz.finish_body en ->Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower YpY) ->
(forall en,reached driver s Qcz.finish_body en ->Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(history_setter_heap bs arr tx msg fence first)) ->
(forall en,reached driver s Qcz.finish_body en ->Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(YaIS start bs)) ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n(YE bs)+59<=w2n tx ->
ordinary_head_inputs s ->
ordinary_cache_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M Bounds Owned Room Publish Heap LowKeep Base InputGap(Heads & Meter).
split.
{ intros u Hist On Cut;exact(proj1(proj1(proj1(Heads u Hist On Cut)))). }
split.
2:{ intros a b op At Fetch NP Stack Body Cut Origin Ga Edge pre Prefix Hist On Time Same.
split;[intro;exact(Heads pre Hist On ltac:(lia))|].
intros Kind;apply(Meter pre Prefix On Time Hist a op Same At Fetch);tauto. }
intros a b At D E Cut Origin Ga.
pose proof Origin as(pre & Prefix & On & Tick & Eq & Hist).
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre(eq_sym Eq)Ga)as Pre.
destruct(Heads pre Hist On Tick)as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof Active as(((ev & rec & tail & root & stack & X & Nest & Spill & _) & _) & _ & _ & Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_ & _ & _ & _ & _ & _ & Caller & _).
pose proof(proj1 X)as(EvHead & Cur & _).
assert(Chain:YaK pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
split.
2:{ intros ep Epi Kind Path Arm Ge en r z Here Edge Entry Run Flow End Gn Stack child slot parent prev Layout.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Data.
pose proof(Yb8 pre a Eq Caller)as Ca.
destruct(Y7T a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Bounds Ca Data Epi)as(Links & Protected & _).
pose proof(Yb8 ep en Entry Links)as Cen.
pose proof(YaP9 start pre a ep en bs tx msg fence first(proj1 Ma)Eq(proj1(proj1 Active))
(YadN bs tx msg fence first pre(proj2(proj1 Active)))Epi Kind Entry Protected)as Frames.
assert(Child:Ybf en child msg).
{ destruct(Journal Prefix Pre a Eq)as(_ & _ & _ & _ & Warm & _ & _).
destruct Warm as(kid & idx & aa & ak & Fc & _ & _ & (Ev & _) & _ & _ & L).
pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
unfold YD in Ev.
change(FLOOKUP(globals(Yl en))(strlit "ev")=Some(ValWord child))in Act;rewrite Entry in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 Protected))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as <-.
exact(Ym7 ep en kid msg(f_equal memory Entry)
(YeyQ a ep bs pl rows n bo arr tx log buf msg fence first _ floor kid Ma Bounds Ca Data Epi Fc L)). }
pose proof(Yzy pre a dir(w2n tx)Eq(Y21 _ _ _ _ _ Cover))as Limit.
pose proof(Ybsw bs pl rows n bo arr tx log buf dir msg fence first a ep _ floor ws packet(w2n stop-w2n packet)
Ma Ca Bounds Data(proj2(proj1 Ga))Limit Epi)as Seed.
pose proof(YP _ _ _ _ Epi Ma)as Mep.
pose proof(YcTA bs pl rows n bo arr tx log buf dir msg fence first ep en Mep Entry Seed)as SeedEn.
assert(Sizes:forall b len,owns b len ->88<=w2n b /\24<=len).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low & Size & _);auto. }
assert(Reads:YeO dir(w2n arr+128) (w2n tx)owns en).
{ apply(Ym8 _ _ _ _ ep en Entry).
refine(YdoY dir tx(w2n arr+128)owns a ep bs pl rows n bo arr log buf msg fence first _ floor Ma
Ca Bounds Data Epi Sizes(Ym8 _ _ _ _ pre a Eq(YMX pre _ _ _ _ _ Incl Cover))). }
pose proof(Yn3 pre a en(Ymc pre a Eq) (Yn3 a ep en Protected(Ymc ep en Entry)))as Through.
assert(Order:YZw en child).
{ pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
unfold YD in EvHead,Act.
rewrite(proj1(proj2 Through))in Act by(cbn;tauto).
rewrite EvHead in Act;injection Act as <-.
destruct(proj1 X)as(_ & _ & _ & base & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & Above).
exists fp,top;split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact F0|].
split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact S0|exact(conj Ord Above)]. }
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Here))as FinishAt.
assert(Mpre:mapped pre)by(change(mapped(Yl pre));rewrite <-Eq;exact Ma).
pose proof(YgvM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start pre a ep en z r lower Mpre(path_mapped _ _ _ _ M FinishAt)
(proj1(proj1 Active)) (proj1(proj2 Active))Storage Caller Bounds Eq Epi Kind Entry Through Frames
(conj(proj1 Gn)Cen)Owned Room Base Run Flow ltac:(lia) (Heap en FinishAt) (Publish en FinishAt))as Packed.
pose proof(epilogue_cache_clear start a ep bs pl rows n bo arr tx log buf dir msg fence first floor packet _
Ma Ca Bounds Data Limit(proj1(proj2 Ga))(proj2(proj2 Ga))Epi)as(Gap & Carry).
assert(Live:forall w q,YaA pre w q ->YaA en w q).
{ intros w q Initial;change(YaA(Yl en)w q);rewrite Entry.
apply Carry;change(YaA(Yl a)w q);rewrite Eq;exact Initial. }
pose proof(YgBq start pre ep en bs pl rows n bo arr tx log buf msg fence first child slot parent prev
(proj1(proj1 Active))Kind Entry Through(proj1(proj2 Active))Storage(proj1 Layout)Live)as EntryGap.
refine(child_rows_at_entry start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
en child slot parent prev r z Run End Reads Bounds SeedEn Sizes(proj1 Layout)Frames Order Owned Room(proj1 Gn)
(Publish en(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Here)))Base InputGap Cen Child Packed EntryGap
(proj2(proj2 Gn)) (Heap en FinishAt) (LowKeep en FinishAt)_).
intros site x args ls Lex Call.
pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _ & _ & _ & Fr & _).
assert(Ae:YD ep child)by(change(YD(Yl ep)child);rewrite <-Entry;exact Act).
exact(YgSS ep(set_locals ls(dec_clock x))bs pl rows n bo arr tx log buf dir msg fence first floor
Mep Bounds Links(proj1(proj2 Ge))Gap Seed
(YaaV ep x _ eq_refl(@Ybo7 HostMemory.HostMemory ep child site x args Mep Ae Fr
(Yn _ _ _ _ _ _ Here(Yac _ _ _ _ Lex))Call))). }
intros q args x ls rt v z Hit Here Enter call Ev Time Same Gc Ne.
right;exact(Yct4 pre call bs pl rows n bo arr tx log buf msg fence first _ dir
(eq_trans Same Eq)Caller(Y21 _ _ _ _ _ Cover) (Storage ev rec tail Chain)).
Qed.
End Driver.
End QaAV.

Module QdI8.
Import Qbe Qcv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import QamL QakU Q6t QLQ QhN Qa2 Qj8 Qag.
Definition YcH0(p:prog 64):=match p with
| Dec k _ _ _=>bool_decide(k=strlit "auths")
| _=>false end.
Local Example outside_auth_start:forallb(YaE YcH0 YaRC)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example checked_auth_prefix:before_setter YcH0 Yk6(preserves_key journal_key 10)Ycy=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YkdL {F}(en gate:state 64 F):
mapped en ->reached Ycy en Yjc gate ->
FLOOKUP(globals gate)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M R.
assert(Hit:YcH0 Yjc=true)by reflexivity.
pose proof(Yb3t YcH0 en gate _ outside_auth_start(proj1 M)R Hit)as Visit.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)journal_key=FLOOKUP(globals en)journal_key).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->P x ->P y).
{ intros x y Eq E;unfold P in *;now rewrite(f_equal snd Eq:globals y=globals x). }
refine(YfuD YcH0 Yk6(preserves_key journal_key 10)Ycy en P Same _ _ _ checked_auth_prefix
en Yjc gate(lr0 _ _)eq_refl Visit Hit).
- intros q Pure x o z Path Live E Good;pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mx.
exact(Same x z(Ydf no_reads YgZ q Pure x z o(proj1 Mx)E)Live).
- intros q f xs Off Write Here x body ls rt o z Path Live(vs & Args & Look & Tick)E Good.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mx.
rewrite(proj1 Mx)in Look.
exact(eq_trans(Ybw journal_key 10 f Write vs body ls rt Look(set_locals ls(dec_clock x))z o(proj1 Mx)E)Live).
Qed.
End QdI8.

Module QbZx.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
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
Import Parameters SourceSemantics.
Import QaL Qbgd Qamp Qes Qm9 Qfn.

Import Qao0 QtS Qj6 Qjn.
Import Qao Q3N QrW QbD QjZ.
Import asm.
Import panLang.
Import Qa8 QSP Qap1 Qpp Qap QfL Qe2 QaB.
Import extra.
Import QDi QaiG Qiu Qdk.
Import Qbl Qbg Q3u QyY Qbe.
Import Qbzp.
Import Q6t Qbr QaW.
Local Opaque evaluate Yi.
Import QLQ QdI8 Qj8.
Local Opaque Ygk.
Theorem YbCs {F}(s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y7g=Some(ValWord msg) ->
Ysb s msg bs ->evaluate(Ycy,s)=(Ydq raised ret,t) ->
exists written second stop head last te ben auths count r,Yo s written /\sourceBase<=w2n written /\w2n written+88<=w2n second /\
YEZ head Yl3 written 20 24 second /\Yyf head second stop 20 24 /\scan head /\YSS s head written /\
FLOOKUP(globals head)journal_key=FLOOKUP(globals s)journal_key /\
reached Ycy s Ygk head /\evaluate(Ygk,head)=(r,last) /\YaU r /\clock t<=clock last /\Yl t=Yl last /\
Yj s msg 8=Word te /\Yj s msg 0=Word ben /\Yj head te 144=Word auths /\Yj head te 152=Word count /\
Ya head(strlit "written")written /\Ya head(strlit "set_for")second /\
Ya head(strlit "msg")msg /\Ya head(strlit "te")te /\Ya head(strlit "benv")ben /\
Ya head(strlit "auths")auths /\Ya head(strlit "n")count /\Ya head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(Yf1g Ycy s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec(reached_root _ _)Run)
as(tab & second & stop & gate & outer & te & ben & H & Base & Order & St & New & Sg & Fg & Site & Tail & Frame & Tv & Bv & W & Sf & Lm & Lt & Lb).
pose proof(YkdL s gate M Site)as Key.
rewrite authorization_loop_shape in Site,Tail.
destruct(YbrF _ _ _ _ _ _ _ _ _ Site Tail)as(auths & u & ReadA & At1 & R1 & F1).
destruct(YbrF _ _ _ _ _ _ _ _ _ At1 R1)as(count & v & ReadN & At2 & R2 & F2).
destruct(YbrF _ _ _ _ _ _ _ _ _ At2 R2)as(i & last & I & At3 & R3 & F3).
injection I as <-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in * end.
assert(At:reached Ycy s Ygk head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(Ygk,head))as[r z]eqn:E.
assert(Exit:YaU r /\Yl t=Yl z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first[reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_ <=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _ <-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow & Finish).
assert(Time:clock t<=clock z)by(pose proof(YaN _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(YJb _ _ _ _ ReadA)as(a & La & A);change(Ya gate(strlit "te")a)in La;unfold Ya in La,Lt;rewrite Lt in La;injection La as <-.
destruct(YJb _ _ _ _ ReadN)as(a & La & Nn);unfold Ya in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as <-.
assert(Sh:scan head)by(exact(Yyt gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _ M Site)
eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact Key|].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold Ya in *;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
End QbZx.

Module QMY.
Import QaXf.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdI QsJ QaMR QcD QJ7 Qp7 QaD Qu7 QrK QCH QaI Qa9 Qaoq QaG Qac0 Qar QaO Qbm QaT QrE.
Open Scope N_scope.


Import QK9 Qafm Qr3 QlE Qcd Qe0 Qc9 Qds QBQ QuV QaR QasL.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YbhV(s:S)bs arr tx log:
YyP s tx log ->cache_journal_clear s bs arr tx log.
Proof.
intros(_ & rn & Name & _ & Targets)world item Ready Placed b len Seg Up Late count i hp r N Lt Slot H R No.
pose proof(eq_trans(eq_sym Name)N)as Same;injection Same as <-.
destruct(Targets i Lt)as(tab & key & val & Cell & _ & _ & off & Member & (_ & At)).
rewrite Slot in Cell;injection Cell as <-.
exfalso;apply No;exists off;split;[cbn in Member|-*;tauto|exact At].
Qed.

Definition YoW(s:S)tx fence:=
storage_before s tx fence /\forall tab,Yj s tx 32=Word tab ->Yj s tab 64=Word(n2w 1).

Theorem YbAF(s:S)bs pl rows count bo arr tx log builder msg fence first:
Yak s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n log+YH<=w2n tx ->
Ybt s log ->YoW s tx fence ->YyP s tx log ->
exists address,YjE s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx).
Proof.
intros Active Base LogBound Names Cold Journal.
destruct(YcRu s bs pl rows count bo arr tx log builder msg fence first Active Base LogBound Names Cold Journal)
as(address & prior & (rn & State) & Floor).
exists address,prior;split;[exists rn,[];exact State|exact Floor].
Qed.
End QMY.

Module Q1o.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdI QsJ QaMR QcD QJ7 Qp7 QaD Qu7 QrK QCH QaI Qa9 Qaoq QaG Qac0 Qar QaO Qbm QaT QrE.
Open Scope N_scope.


Import QK9 Qafm Qr3 QlE Qcd Qe0 Qc9 Qds QBQ QuV QaR QasL.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QMY QD6 Qbo Qa4 QZ.
Import lemmas.

Lemma YbIm(s:S)bs tx fence:
Y7s s bs tx fence ->storage_before s tx fence ->YoW s tx fence.
Proof.
intros(old & fresh & _ & Tr & Ready)Storage;split;[exact Storage|].
intros tab Slot.
destruct Storage as(addr & _ & (_ & Field) & Empty & _).
rewrite Slot in Field;injection Field as <-.
destruct(Ybg s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & (_ & Cell) & _).
change(Yj s tx 32=Word(Yv outer))in Cell.
rewrite Slot in Cell;injection Cell as ->.
assert(I:List.In outer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ready outer I)as R.
pose proof(YfFj s fence outer R Empty)as Zero.
destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & [(Lay & Head & _)|(pos & next & ((Lay & _) & _) & Range & Twice)]).
- exact(proj2(Head 64 _(or_intror(or_introl eq_refl)))).
- destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _).
rewrite(proj2 Zero)in Count;injection Count as <-;change(w2n next=2*0)in Twice;lia.
Qed.

Lemma Ycdi(s en after:S)bs tx fence packet stop h:
Y7s s bs tx fence ->storage_before s tx fence ->w2n fence<=w2n packet ->
table_heap_frame s en packet stop ->table_heap_frame en after h h ->YoW after tx fence.
Proof.
intros Cold Storage Below[P Q _[Grow _]_ T D _ K] [Q' _ _ _ _ T' D' _ K'].
pose proof(eq_trans(eq_sym Q)Q')as E;injection E as <-.
assert(Keep:forall a,w2n a+8<=w2n fence ->memory after a=memory s a)
by(intros a Fit;rewrite K' by lia;apply K;lia).
split.
- exact(YDb s after tx fence Storage(eq_trans D' D)(eq_trans T' T)(fun a _=>Keep a)).
- pose proof(proj2(YbIm s bs tx fence Cold Storage))as Next.
destruct Storage as(addr & _ & (_ & Field) & _ & Floor & Bound).
intros tab Slot;unfold Yj in *.
rewrite Keep in Slot by(rewrite Yq by(pose proof(w2n_lt fence);lia);lia).
rewrite Field in Slot;injection Slot as <-.
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt fence);lia);lia).
exact(Next _ Field).
Qed.

 
Definition Yll2(s t:S)tx:=
forall tab,Yj s tx 32=Word tab ->
Yj t tx 32=Word tab /\Yj t tab 56=Yj s tab 56 /\
Yj t tab 64=Yj s tab 64.

Lemma Ybmj(s t:S)tx fence:
YoW s tx fence ->Yll2 s t tx ->
memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
YoW t tx fence.
Proof.
intros((tab & _ & (Dom & Field) & Root & Bounds) & Next)Frame D T.
destruct(Frame tab Field)as(Link & Rt & Cursor).
split.
- exists tab;split;[exact T|split;[split;[now rewrite D|exact Link]|]].
split;[unfold Yd5;now rewrite Rt|exact Bounds].
- intros q Slot;rewrite Link in Slot;injection Slot as <-.
rewrite Cursor;exact(Next _ Field).
Qed.
End Q1o.

Module QSR.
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
Import QbX QY QNj QLt QZ QaD QrK Qj8 QK9 QNM QN Qaq Qar QaO Qad QaT QcC.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.


Import QIR Qbo QaR Qub QOx.

Import QaIJ QaNl Qa9 QaI Qbm QMY Q1o QrE.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_outside_message(e site:S)bs tx log msg fence first hp top owns:
YZ e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->
w2n log+YH<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
Yep tx log e ->YoW e tx fence ->
Yep tx log site /\YoW site tx fence.
Proof.
intros Group Owned H Last Grow Bs Ts D B Keep Below Key(Links & OldJournal)St.
pose proof Group as(h & _ & fresh & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _).
pose proof(Yl8 e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n a+8<=w2n fence ->memory site a=memory e a)
by(intros a Fit;apply Keep;[lia|now left]).
split.
2:{ refine(Ybmj e site tx fence St _ D(eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold Yj;apply Low;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(YdLI e site bs tx msg fence first hp top owns fence(w2n first-w2n fence)
Group H Last Grow(N.le_refl _) (or_introl Owned)Bs Ts D B _ Links).
intros a End Away;apply Keep;[exact End|lia].
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj site(YgA log i)off=Yj e(YgA log i)off).
{ intros i off Lt Fit.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(YaCN e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(YAV e hp r b len T Seg)as(L & _ & Upper).
destruct(YUJ off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(Ybg e tx _ _ spec Tr Tin)as(xs & q & ys & _ & (Dom & _) & _).
assert(Slot:Yaj e tx(record_offset spec)(Yv r))by(split;[exact Dom|now rewrite Off]).
pose proof(Ye3Z e bs tx msg fence first owns hp spec r Group H Tin Slot(proj1 T)
fence(w2n first-w2n fence)b len Owned Seg)as Away.
unfold YA in In;unfold YS in Away;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QSR.

Module Qalh.
Import lemmas.
Import QAw QSR QIR QMY QrK Qj8 QaD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpM QY QT Qah Qb1 Qkj QU Qns Qyc Qc5 QbC Qce QZ Qap Qbg QhX QaE Qfn QaV QQ QaQ QdH Qfc QuT Q7n QyY Qab Qbq Qjn QAE QeG Qao QJ QaW Qbv Qag Qm9 Qes QhK Qft Qaa QaR QN QG QdE Qad Qbl QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa10 QatF QadI QCc Qno Qtf QrF Qae.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+YH<=w2n tx.
Definition depth_journal(s:S):=
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s /\
Yep tx log s /\YoW s tx fence.

Lemma depth_journal_frame(s t:S):
YG ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_journal s ->depth_journal t.

Proof.
intros Rec Region Ms Gl Dom Byte Keep(D0 & Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp & old & fresh & warm & Ptr & Al & Max & _ & _ & Fm & Msg & End & _).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite Yq in * by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.

Theorem depth_journal_calls(en z:S)r:
mapped en ->YD en ev ->YG ev ->YdJ ev ->
depth_journal en ->owns fence(w2n first-w2n fence) ->
evaluate(YaX,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site f args x body ls rt o y,YDU f=true ->YJ site f args ->
reached YaX en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->depth_journal call ->depth_journal y) ->
depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:YdX YaX en depth_journal YaX).
{ refine(YbdT en ev msg depth_journal M A R C(proj1(proj2(proj2(proj2(proj1 Seed)))))
(fun s t=>depth_journal_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(YbQ YaX en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaN _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_journal_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow || contradiction.
Qed.
End Depth.
End Qalh.

Module QbAJ.
Import QaD.
Import QRk Qalh QSR QrK Qj8.
Import QKV Qan1.
Import Qaz3 QaA6 QbC Qh5 Qbc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QV7 Qbg QZ QaE Qac Qaa Qae QND QaV Q6n QpM QhN Qbe Qag Qcv QdH Qns Qd1 Qbv QN5 Qbr Qb1 Qap Qeq QaF QaJ Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Open Scope N_scope.
Local Opaque evaluate.

Import Q7n Qm9 Qes Qfn QaR QhK QfG Qaq QfU Qy7 QRT QarL Qc5 Qd7 Qadw Qiu QbM QhJ Qa2 Qad Qbx Qa9 QHM QHN.
Import QsF QazH.
Import Qbe Qan3 QT QalS QAV Qqv Qbw QaE Qbr QQ QMe Qab QJ Qag Qd1 QN Qik Qam.

Import extra.
Local Opaque evaluate Yi.
Local Lemma fee_globals {F} f:@Yps f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qik.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(YbP 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yps in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.


Import QAw QadI QatF QFo Qno Qtf QaW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Theorem phased_dispatch_journal(en z:S)r:
mapped en ->YD en ev ->YG ev ->YdJ ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(YaF,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall gate,reached YaF en Yy6 gate ->P gate ->YaqV gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->Yyh f=true ->f<>strlit "memcpy" ->YJ site f args ->
reached YaF en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YD call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t
Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
(forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
Yj t ev 112=Yj s ev 112 ->Live R t).
{ intros R Reg s t Ms(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St)hp top i Hi AA AK A B Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R(proj1 Gr)Reg Ptr Top(proj1 Span)
_ _ Dom Byte _ LogBefore Count Fee St);try(apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h & _ & _ & _ & Ptr0 & _ & _ & _ & _ & Lo & Fit & End & _).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite Yq in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(Yad5 s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i
Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+ refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i
Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+ refine(YwK s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg
Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,
R fence(w2n first-w2n fence) ->
reached YaF en root initial ->
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) ->
(forall q,extra q=true ->YdX root initial(Live R)q) ->
site_invariant_check(fun q=>extra q ||YaAS q)(fun q f=>outside_copy f &&mark q f)root=true ->
YdX root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(Ya6c root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(Yn _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply orb_true_iff in Test as[Pure|Store].
+ exact(Same s t Ms(Ydf no_reads YgZ q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+ pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(SiteEv:YD s ev)by(unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
* destruct q;try discriminate Msg;pose proof(YKN _ _ _ _ _ Run Good)as ->.
destruct(YaGL _ _ Msg)as(i & Inside & ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yavj en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(QarL.Y2p _ _ _ _ Run)as[v V].
destruct(YKT YVO YnV dispatch_writer_exclusion YaF FEMPTY dispatch_message_shapes
en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybi _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yo;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbE s t _ _ _ _(Ybc s _ msg(n2w i)Named)V Run))a).
-- unfold Yj;apply(proj2(proj2(YbE s t _ _ _ _(Ybc s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Room & Top & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as <-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
* destruct q;try discriminate Frame;pose proof(YKN _ _ _ _ _ Run Good)as ->.
destruct(YaqU _ _ Frame)as(i & Inside & ->).
pose proof(proj2(Ybi _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yo;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(Ysh s t _ _(ev+n2w i)%w scratchStart Ms(Ydy s _ ev i SiteEv)
ltac:(rewrite Yq by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(QarL.Y2p _ _ _ _ Run)as[v V].
destruct(YKT Y3e YnV dispatch_frame_nested YaF FEMPTY dispatch_frame_shapes
en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w & ->).
unfold Yj;apply(proj2(proj2(YbE s t _ _ _ _(Ydy s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yq in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(Yn _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cur:YD x ev)by(unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs & Args & Lookup & Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(YbP 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcG x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(Yae3 x y args body ls rt ret(proj1 Mx)Enter Run)as(h & nb & Hp & _ & _ & Mem & D & B & _ & G & Top & Fit & End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as <-.
refine(Move x y Mx Prior h(Yaa h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(Ymq h nb)
ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(Ya3Q f Mut)as[Fee|Data].
+ pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yo y hp)by(unfold Yo;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
* intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(YgH body(set_locals ls(dec_clock x))a(proj1 Mx)
(Ya2n x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
* exact(YgH body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx)
(YSz x _ _ _ _ _ ev _(proj1 Mx)Cur(YZP ev Rec)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+ pose proof(YbQ YaF en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaN _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur
(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:YdX YaF en P Yy6).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & FloorH & _).
destruct(Ybd1 s t h o Ms Ptr Max Run Good)
as(mid & last & Visit & Named & Tail & End & Top & Fit & G & Dom & Byte & Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yaa h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(Ymq _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yj;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
pose proof(YP _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yaa h(n2w 24))in *.
set(R:=Yag owns h top).
assert(Expanded:YZ mid bs tx msg fence first R).
{ refine(Y8S s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1(proj1 Prior))))Ptr Top(Ymq _ _)ltac:(lia)
(G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_ & Cat) & Sep) & Rest) & Extra);exact(conj(conj(conj(conj Expanded Cat)Sep)Rest)Extra). }
assert(Copied:YaAp mid ev msg).
{ exact(Ya15 s mid ev msg bs tx fence first h owns(proj1(proj1(proj1(proj1 Prior))))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached Yj8 mid site x ->YNV site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid Yj8(fun _=>false)YNV(or_introl Region)To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)
as((((Rt & Cat) & Sep) & Rest) & Extra).
exact(conj(conj(conj(conj(Yd4 last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:YdX YaF en P YaF).
{ refine(Check owns en YaF copy_leaf Y00 Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow || contradiction.
Qed.
End Dispatch.
End QbAJ.

Module QbuV.
Import Qalh QSR QrK Qj8 QaD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QAw QadI QatF QiN QfU Qaa Qao Qak Qap QY Qbo Qbg.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap_journal(en x z:S)site args body ls rt r:
mapped en ->Yf0 en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached YaF en site x ->YJ site(strlit "compute_jumpdests")args ->
QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YaPJ _ _ _ Here(or_introl eq_refl)))
as((fp & sp & Fp & Sp & Range & Upper) & (h & fp0 & sp0 & (_ & Fp0 & Sp0) & _ & _ & Floor & _)).
rewrite Fp in Fp0;injection Fp0 as <-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(YmM 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(Yaqc x z args body ls rt v Mx Enter Eval)as(len & -> & N & Fit).
destruct(Y2X call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm & _ & Base & End & G & Keep).
pose proof(proj1 Gr)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Top:Yo z hp)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)
by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns(proj1 Gr)Region Ptr Top
(N.le_refl _)_ _ D B _ LogBefore _ Fee St);try(rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(YHT call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+ refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+ refine(YwK call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* unfold Yj;apply Keep;right;lia.
Qed.
End Dispatch.
End QbuV.

Module QbUn.
Import Qae.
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
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QmF Qbf Qmy Qfv Qbb QuG Qy2 Qbn.

Import QON QrE QcD Qac0.
Import pan_commonProps.
Import QbCU QRV.
Import Qaah QamX QxQ Qcb QlC.

Import HostMemory.
Import Qaz6 QMY.
Theorem Ygnc(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns
(in_block:option bool)row dst key value ret:
YZ s bs tx msg fence first owns ->
List.In row(YBg in_block) ->
(match in_block with Some false=>record_offset row<>32|_=>True end) ->
Yj s(YLr in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YoW s tx fence ->Yj t tx 32=Yj s tx 32 ->
YoW t tx fence.
Proof.
intros R Member Different Slot M T K V Run((tab & TxName & (Dom & Field) & Root & Below & End) & Next)Preserve.
split.
- refine(YeIs s t bs tx msg fence first owns in_block row dst key value ret R Member Different Slot M T K V Run _ Preserve).
exists tab;exact(conj TxName(conj(conj Dom Field)(conj Root(conj Below End)))).
- intros a Name;rewrite Preserve,Field in Name;injection Name as <-.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybg s tx _ fresh peer Tx InPeer)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:match in_block with Some false=>row<>peer|_=>True end)by(destruct in_block as[[]|];try exact I;intros ->;apply Different;reflexivity).
pose proof(YcXA s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl(proj1(proj1 Gr q Iq))M T K V Run)as Keep.
change(Yj s tx 32=Word(Yv q))in Sl;rewrite Field in Sl;injection Sl as ->.

unfold Yj.
rewrite(Keep _ 88 _(or_introl(conj eq_refl eq_refl)));[exact(Next _ Field)|].
unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End QbUn.

Module QbUo.
Import QT.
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
Import QbX QY QNj QLt QZ QaD QrK Qj8 QK9 QNM QN Qaq Qar QaO Qad QaT QcC.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.


Import QIR Qbo QaR Qub QOx.

Import QaIJ QaNl Qa9 QaI Qbm QMY Q1o QrE.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qaz6 QbUn Ql2 Qbge QQ Qaf Qaa QU QaL QbI.
Theorem Ygnb(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool)row dst key value ret:
YZ s bs tx msg fence first owns ->
List.In row(YBg in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj s(YLr in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->

owns tx 72 ->owns log YH ->
YyP s tx log ->YoW s tx fence ->
YyP t tx log /\YoW t tx fence.
Proof.
intros Group Member Side Slot M T K V Run Tx Log OldJournal St.
pose proof Group as(hp & _ & fresh & _ & H & Al & Max & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _ & _ & _ & Bounds).
destruct(Yoy s t hp ret M H Al Max Run)as(_ & (top & Last & At & Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(YawM s t bs tx msg fence first owns in_block row dst key value ret
Group Member Slot M T K V Run))as Keep.
assert(Cells:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72 _ Tx).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
2:{ refine(Ygnc s t bs tx msg fence first owns in_block row dst key value ret
Group Member _ Slot M T K V Run St(Cells 32 ltac:(lia))).
destruct in_block as[[]|];try exact I;cbn[List.In]in Side;lia. }
destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals t)journal_key=Some(ValWord n))
by(rewrite(Yg4V s t _(proj1 M)Run _(or_introl eq_refl));exact Count).
destruct(Bounds _ _ Log)as(_ & _ & Below).
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj t(YgA log i)off=Yj s(YgA log i)off).
{ intros i off Lt Fit.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold Yj;apply(Keep log YH _ Log).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(YaCN s t tx log hp n top n H Count(N.le_refl _)Old Last(proj1 Grow)Next D B _ Cells _).
* intros off r I Field Ready b len x Seg In.
destruct(YUJ off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(List.In_nth_error tx_rows spec Tin)as(j & Nj).
assert(Ne:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact Logic.I. intros ->;cbn[List.In]in Side,I;lia. }
exact(YcXA s t bs tx msg fence first owns in_block row dst key value ret spec j r hp
Group Member Nj Ne Slot ltac:(now rewrite Off) (proj1 Ready)M T K V Run b len x Seg In).
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & prevKey & val & Cell & K0 & V0 & off & I & Dom & Link).
exists tab,prevKey,val;rewrite !Record by lia.
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Link|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QbUo.

Module QaSL.
Import Qbf.
Import QT.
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
Import QbX QY QNj QLt QZ QaD QrK Qj8 QK9 QNM QN Qaq Qar QaO Qad QaT QcC.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.


Import QIR Qbo QaR Qub QOx.

Import QaIJ QaNl Qa9 QaI Qbm QMY Q1o QrE.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qaz6 QbUn Ql2 Qbge QQ Qaf Qaa QU QaL QbI.

Import QaNm QbUo Qa9y QbT Qmy Qayq QdL QaOL QakC Qa4 QON Qbb.

Definition YaCm(s:S)(side:option bool)row dst key(owns:word 64->N->Prop):=
match side with
| None => True
| Some block => (block=true ->row=YaC) /\
(Y6k s dst key \/ (w2n key+record_key_size row<=dimword 64 /\
(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a)))
end.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool)row dst key value ret:
YZ s bs tx msg fence first owns ->
List.In row(YBg in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj s(YLr in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->

owns bs 80 ->owns fence(w2n first-w2n fence) ->YaCm s in_block row dst key owns ->
owns tx 72 ->owns log YH ->
Yep tx log s ->YoW s tx fence ->
Yep tx log t /\YoW t tx fence.
Proof.
intros Group Member Side Slot M ArgD Key Val Run BsOwn FenceOwn Query TxOwn Log(Links & J)St.
destruct(Ygnb s t bs tx msg fence first owns log in_block row dst key value ret
Group Member Side Slot M ArgD Key Val Run TxOwn Log J St)as(Jt & Stt).
refine(conj(conj _ Jt)Stt).
destruct in_block as[block|].
{ destruct Query as(Only & Q).
destruct block;[exact(YaCZ s t bs tx msg fence first owns true row dst key value ret
Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)|
exact(YaCZ s t bs tx msg fence first owns false row dst key value ret
Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)]. }
pose proof(proj1(YawM s t bs tx msg fence first owns None row dst key value ret Group Member Slot M ArgD Key Val Run))as W.
destruct Group as(hp & old & fresh & warm & L).
change(YFq s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(Ybg s msg _ _ row Warm Member)as(pre & r & post & WarmEq & ((_ & Dptr) & _)).
cbn[YLr]in Slot;rewrite Slot in Dptr;injection Dptr as ->.
assert(Iw:List.In r warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
assert(Cold:forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(q & b & len & Iq & Seg & Cell)]]].
- exact(W bs 80 a BsOwn B).
- exact(W tx 72 a TxOwn T).
- apply(W fence _ a FenceOwn);unfold YA in *;clear -MF Fst Msg;lia.
- assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yv r<>Yv q)by(intro Bad;exact(YadE(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(YjU s t hp r key value ret(proj1(proj1 Gr r It))H Max M ArgD Key Val Run b len a
Low Size End(proj1(YeZ _ _)Peer b len Seg)Cell). }
destruct(Yoy s t hp ret M H A Max Run)as(Names & (top & Pt & At & Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Ya7e s t bs tx msg fence first hp top old fresh warm owns L Cold Pt(proj1 Grow)
_ _ Dom Byte Links);rewrite Names by(cbn;tauto);assumption.
Qed.
End QaSL.

Module Qbka.
Import alignment.
Import QS0 QaSL Qalh QMY QIR QaV4 QrK Qb5 Qck QbT Qf8.
Import Qan1 Qy7 Qce.
Import QaE Qbq Qqv Qar6 Qars QKA QyY Qaeq QFo QRk QaxU QfU QsF QDL QaoK QarO.
Import QR2.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qap Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import extra.
Import QcT QaO Qar QauS QaV4 QfT QwC QbT Qb5 QaT Qbb Qcq Qbm QaI QoG Qak Qby Qah.
Import QarN Qard QaWm.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).




Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma mark_journal(s t:S)side row dst key value ret:
(forall b len,base b len ->owns b len) ->
List.In row(YBg side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj s(YLr side bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaCm s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q(Seed & Fee & St)Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret
(proj1(proj1(proj1 Seed)))Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.

Theorem code_mark_journal x z body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->
mapped start ->reached QG.entry_call start(YkU transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(Ynp transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z body ls rt r Sub Rec M At KeyAt En Eval Flow(proj1 Seed))as Post.
destruct Seed as(Seed & Saved);destruct KeyAt as(bs0 & Bs0 & Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set") (Ynp transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
set(key:=YE bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yaha start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(YA0 x transaction_code body ls rt(proj1 Mx)En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(mark_journal call z(Some false) (Build_record_table 40 52 56 8)dst key(n2w 1)v Sub
ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(cbn;tauto)Slot Mx Dst Key Val Eval _(conj Seed Saved)Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YA;rewrite(Ynn key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.


Theorem address_mark_journal x z field body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->mapped x ->
(field=QfT.Ysz \/field=block_reads) ->
(exists key,Ya x(strlit "addr")key /\Yb5 20 owns key) ->
QJ.entry_call x(strlit "htab_set")(Ynp field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow(Seed & Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key & Named & Query).
destruct(YcG x z(strlit "htab_set") (Ynp field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & First & End & Bs & Ts & _).
destruct(YA0 x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(Ya x(strlit "addr")actual)in Actual;
unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(mark_journal call z(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v Sub
ltac:(now left)ltac:(now left)Slot M D K V Eval _(conj Seed Saved)Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
refine(mark_journal call z(Some true)YaC dst key(n2w 1)v Sub
ltac:(apply in_or_app;right;now left)I Slot M D K V Eval _(conj Seed Saved)Post).
split;[reflexivity|now right].
Qed.
End Storage.
End Qbka.

Module QbAK.
Import Qalh QSR QrK Qj8.
Import Qbka.
Import Qan1 Qy7 Qce.
Import QaE Qbq Qqv Qar6 Qars QKA QyY Qaeq QFo QRk QaxU QfU QsF QDL QaoK QarO.
Import QR2.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qap Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import extra.
Import QcT QaO Qar QauS QaV4 QfT QwC QbT Qb5 QaT Qbb Qcq Qbm QaI QoG Qak Qby Qah.
Import QarN Qard QaWm.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).



Theorem warm_phase_journal(en u z:S)q args p ls rt o lower:
mapped en ->YG ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u ->
(forall b len,base b len ->owns b len) ->
Yyh(strlit "warm_address")=true ->YJ q(strlit "warm_address")args ->
reached YaF en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yaf o ->
lower<=clock z ->YD call ev ->P call ->
YD en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_ & Outer)|(key & top & mid & Eq & Mark & Path & At & Name & Al & Size & Copied)].
{ exfalso;exact(YaPP q _ args W Outer Here eq_refl). }
unfold YNV in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(Ya3D q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(Ya3b q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(Ya3a mid u z q key ev p ls rt o lower P(fun _=>False)
(proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms
(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:YzE s msg dst).
{ assert(EvMid:YD mid ev).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Ya3c mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t None(Build_record_table 152 20 24 4)dst key(n2w 1)ret Sub ltac:(now left)I(proj1 Target)Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec Ms T K Val Exec(proj1 Old)Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(YrT key top addresses Al Size)].
Qed.
End Storage.
End QbAK.

Module Qa7w.
Import Qalh QSR QrK Qj8 QaD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qqv Q7V Qbe Qag Qac QMe Qao QaW Qa2 Qah ProtectedGlobal Qajc Qvc QaN Qd7 Qadw Qam.
Import Qcp Qbr QfT QwC.

Import QQP Qafw QAw Qavz QadI QatF QG Qap QY QZ Qbg Qc5 Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_journal_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,Yaix q g ->g<>strlit "acct_empty" ->
reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).

Theorem account_journal_calls input ctxt s0 k(x z:S)site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->Yyh f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
YJ site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YG ev ->owns fence(w2n first-w2n fence) ->
P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness & Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t
Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold Yyh in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(YaMU x z f args body ls rt r P lower YuB account_leaf 5 M _ _ _ Non
(YaL3 f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply Y2B in A;subst a;exact(Witness u o t At Run Out Time Prior).
+ destruct(YacD a A)as[tab ->].
destruct(YTh tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YP _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(YkU tab)(strlit "htab_set")(Ynp tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time
(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbQ body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
destruct(YcG u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(Y3g(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top & Top & Grow).
destruct(Y3f sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(YXs sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbD name _(Ybw name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top
(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))LogBefore _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbD _ _(Ybw _ 5)_ empty_count sub t _(proj1 Mu)Run). }
split.
+ exact(YHT sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbD _ _(Ybw _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
* refine(YwK sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YUv input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End Qa7w.

Module Q0t.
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
Import QbX QY QNj QLt QZ QaD QrK Qj8 QK9 QNM QN Qaq Qar QaO Qad QaT QcC.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.


Import QIR Qbo QaR Qub QOx.

Import QaIJ QaNl Qa9 QaI Qbm QMY Q1o QrE.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_scratch(e site:S)bs tx log msg fence first hp top owns key low:
low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->
owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->
YZ e bs tx msg fence first owns ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->
w2n log+YH<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
Yep tx log e ->YoW e tx fence ->
Yep tx log site /\YoW site tx fence.
Proof.
intros Start BS Size Owned Prefix Group H Last Grow Bs Ts D B Keep Below Key(Links & OldJournal)St.
pose proof Group as(h & _ & fresh & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _).
pose proof(Yl8 e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory site a=memory e a)
by(intros a L Fit;apply Keep;lia).
split.
2:{ refine(Ybmj e site tx fence St _ D(eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold Yj;apply Low;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(YMx e site bs tx msg fence first hp top owns key 64 low
Group H Last Grow ltac:(right;split;lia) (or_introl Owned)Bs Ts D B Start(or_intror Prefix)Keep Links).

- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj site(YgA log i)off=Yj e(YgA log i)off).
{ intros i off Lt Fit.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(YaCN e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(YAV e hp r b len T Seg)as(L & Width & Upper).
destruct(YUJ off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(Ybg e tx _ _ spec Tr Tin)as(xs & q & ys & _ & (Dom & _) & _).
assert(Slot:Yaj e tx(record_offset spec)(Yv r))by(split;[exact Dom|now rewrite Off]).
pose proof(Ye3Z e bs tx msg fence first owns hp spec r Group H Tin Slot(proj1 T)
key 64 b len Owned Seg)as Away.
pose proof(Ye3Z e bs tx msg fence first owns hp spec r Group H Tin Slot(proj1 T)
(n2w 88) (w2n bs+80-88)b len Prefix Seg)as LowGap.
unfold YS in LowGap;change(w2n(n2w 88:word 64))with 88 in LowGap.
unfold YA in In;unfold YS in Away;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & k & val & Cell & K & V & off & I & Dom & Slot).
exists tab,k,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Q0t.

Module Qb5k.
Import Qalh Q0t QrK Qj8 Qa7w QaIZ QpP QfN Qf8.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaT Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qap Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Definition journal_read_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call(YkU tab)u ->
YJ(YkU tab) (strlit "htab_set")xs ->
QJ.entry_call u(strlit "htab_set")xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).

Theorem storage_journal_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
YG ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
journal_read_sites lower body call ->
account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & tab & ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin
(Yn _ _ _ _ _ _ At Visit))as(bs0 & Name & Key).
destruct Seed as(Seed & Fee & St).
pose proof(proj1(proj1(proj1 Seed)))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
destruct(YcG x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjn en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yo z h)by(unfold Yo;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BSKey KeyLog
_ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)
Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ykg.
- intros;apply W;lia.
Qed.
End Storage.
End Qb5k.

Module Qb5l.
Import Qalh Q0t QrK Qj8 Qa7w QaIZ QpP QfN Qf8.
Import Qft Qag Qmc Qdd.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaH5 QaW QA5 QbK Qau QafO QY4 QQ5 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import Qbn QBS Qaah Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Q7V QMe Qd1 Qbv.
Import QamX QW1 QRV Qar Qa4.
Local Opaque evaluate Yi guestAst.

Import Q8O QW1 Q83 QavA.

Import QAw QCc QaFX Qarb Qes Qa2Z Qa6 QfU Qain QabH Qfc QdH Qap Qae Q7X QamX QZ QdZ.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after ev ->
reached Yax after YaX depth ->Yx depth=Yx after ->
reached YaX depth YaF en ->reached YaF en after_block_read s ->
(forall b len,base b len ->owns b len) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(after_block_read,s)=(r,t) ->YaU r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec & _ & rec0 & Cur & Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut
(((Gr & Ix) & (Cold & Cache) & (Q & Link & Src & Dst)) & Fee & St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YN _ _ C _ _ Hit)as Code.
destruct(Y4L s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & _).
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & Early).
assert(Order:Ya9(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
pose proof(Yn _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read s w D Origin
(Yn _ _ _ _ _ _ At Rel)Order)as(nib & Bound & Gap).
pose proof Live0 as(h0 & H & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ykg).
pose proof(Y65 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns
Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Top & Al & Lim & _ & _ & _ & _ & _ & BsT & TsT & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YjH s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yhk after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next & Hn & Grow).
unfold Yo in Top;rewrite Top in Hn;injection Hn as <-.
assert(Check:List.forallb(Qah.entry_ok journal_key Yq1)(functions guestAst)=true /\
keeps_key journal_key Yq1 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YE bs) (w2n w)
Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow)
(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore
(Yao _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(YaFa input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v
D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yd4 s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+ destruct(Yhk after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next & Hn & Grow).
unfold Yo in Top;rewrite Top in Hn;injection Hn as <-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w
Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))
(Yao _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)
Name Keep(proj1 Gr)Cold Cache)).
+ split.
* destruct(YU4 s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts))
(fun a Low High=>Keep a ltac:(lia)High))as(Storage & Rows).
exact(conj Storage(ex_intro _ top(conj Top(YNH t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
* destruct(YFU _ depth C To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(Y5k depth s _(YN _ _ C _ _ To)Order0 Rel)as(fp & sp & Fp & Sp & Range).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Ya1s input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit
ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yj t msg i=Yj s msg i).
{ intros;unfold Yj;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Qb5l.

Module QaZc.
Import Qaa7 Qalh QbAJ QbuV QbAK Qa7w Qbka Qb5k Qb5l QaD.
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QaNE QwC.
Import QaIZ QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QaHG QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yag
(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).

Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal(after:S)frame:=
forall depth,reached Yax after YaX depth ->
Yx depth=Yx after ->
~(exists te,Yj after msg 8=Word te /\Yj after te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->
reached YaX depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YD call frame ->J frame call ->J frame y.

Theorem journal_helpers input ctxt s0 k(after depth:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start Yax after ->
wrapper_packet_origin start lower Yax after msg packet ->Covered ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->YD after frame ->mapped depth ->
reached Yax after YaX depth ->Yx depth=Yx after ->

w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
owns fence(w2n first-w2n fence) ->
(forall en,reached YaX depth YaF en ->Yf0 en(frame+n2w 112)%w) ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
delegation_journal after frame ->
~(exists te,Yj after msg 8=Word te /\Yj after te 152=Word(n2w 0)) ->
forall site f args x body ls rt o y,YDU f=true ->YJ site f args ->
reached YaX depth site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq BSKey KeyLog LogBefore Region Order(_ & Plain)Auth NZ.
pose proof(proj1 Layout)as Rec.
assert(Ev:YD depth frame)by(unfold YD;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Yca depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:YdJ frame)by(apply YkS;rewrite <-(proj2 M);
apply(Yca depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YD call frame).
{ unfold YD;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yam _ _(proj1 active_writer_table)YaX depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YDU in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- exact(Auth depth At Eq NZ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaF,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbQ YaX depth site x _ args YaF ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur(proj1 Data0))as(Recipient & Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut
(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> & _)|(k0 & t0 & m0 & -> & _)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)
by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+ exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+ pose proof(Yn _ _ _ _ _ _ Entry V)as Leaf.
pose proof(YbQ YaX depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Sub))Rec RegionR Init
(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower Yax after p sub Decls Begin Origin(Yn _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd
(conj _ _))).
* intros d res last Inside Exec Flow0 Budget Start.
pose proof(YbQ YaF call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(Yn _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
* intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_ <-].
pose proof(Yn _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last QfT.Ysz fn setloc out result CoverR Rec MapA(or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh QfT.Ysz
Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(Yn _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0(Yn _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower Yax after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(YaqW u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.

End Tail.
End QaZc.

Module QaPx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpM QY QT Qah Qb1 Qkj QU Qns Qyc Qc5 QbC Qce QZ Qap Qbg QhX QaE Qfn QaV QQ QaQ QdH Qfc QuT Q7n QyY Qab Qbq Qjn QAE QeG Qao QJ QaW Qbv Qag Qm9 Qes QhK Qft Qaa QaR QN QG QdE Qad Qbl QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa10 QatF QadI QCc Qno Qtf QrF Qae.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QAw Q3u Q3N QLQ QrW Qmd Qax.
Local Example delegation_ws:keeps_key(strlit "ws")Ynx Ycy=true.
Proof. vm_compute;reflexivity. Qed.

Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Theorem authorization_cache_at_loop(call head:S)written:
mapped call ->YG ev ->owns fence(w2n first-w2n fence) ->
reached Ycy call Ygk head ->
Yo call written ->YSS call head written ->Data call ->
(registered_scan_tables head bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
YbA head msg) ->Data head.
Proof.
intros M Rec Region Path H(Names & Dom & Byte & (hp & h & P & Q & Le) & Keep)
((Gr & Ix) & (Cold & Cache) & Fields)Scan.
pose proof(proj1(proj1 Scan))as(top & os & fs & wm & Ptr & A & Max & _).
unfold Yo in H,P,Q;rewrite H in P;injection P as <-.
unfold Yo in Ptr;rewrite Ptr in Q;injection Q as <-.
pose proof(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 M)delegation_ws Path))as World.
split;[exact Scan|];split.
- refine(packet_cache_message_write start call head written top bs pl rows n bo arr tx log buf msg fence first packet 48
H Ptr A(conj Le Max)ltac:(lia)ltac:(lia)ltac:(lia)World _ Dom Byte _ Cold Cache).
+ intros k[-> | ->];apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
- refine(YwK call head bs tx msg fence first addresses written top 48 ev owns(proj1 Gr)Region
H Ptr Le ltac:(lia)ltac:(lia)ltac:(lia)Dom Byte _ _ _ Fields).
+ apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
+ unfold Yj;apply Keep;right.
destruct Rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite Yq by lia;change(scratchStart<=w2n ev+112);lia.
Qed.
End Depth.
End QaPx.

Module QaQN.
Import Qaq.
Import Qag Qap Qy7.
Import QaA Qas QgA Qfc QaR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfT QKV QavS Qht Qcp QY Qah Qb1 QarO Qan1 Qaeh Qns Qain QatY QWB QsF Qqv Qama Qaeq QKA Qy7 Qyc Qau Qc5 QbC Qce Qan Qbg QaE Qaj QaN Qfn Qast QaV QQ QdH QQP Qawr Qars Qard QarN QFo QP6 Qar6 QyY Q9P QCM Qab Qai Qbq QfU Qe6 Qawc Qao QJ QaW QavR Qm9 Qes QhK Qft Qaa QN QG Qaz Qam QdZ QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws
after depth call frame msg tx log buf dir floor fence first packet stop w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let owns:=Yag(fun b len=>YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\len=Yc5 bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n bo<=w2n arr ->w2n pl+64<=w2n bs ->
w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->
opened_child_layout after frame ->reached Yax after YaX depth ->
Yx depth=Yx after ->reached YaX depth YaF call ->
YD call frame ->Yj call frame 112=Word msg ->Ysb call msg bs ->
Yj call frame 168=Word w ->YzE call msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
lower<=clock(snd(evaluate(YaF,call))) ->scan call ->
(forall q name xs u p loc sh r z,
Yyh name=true ->name<>strlit "memcpy" ->Y00 q name=true ->
YJ q name xs ->reached YaF call q u ->QJ.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->Yaf r ->YD sub frame ->
scan sub ->scan z /\forall a,YiS pl bo a ->memory z a=memory sub a) /\
forall gate,reached YaF call Yy6 gate ->YaqV gate frame msg.
Proof.
intros D start owns scan U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound Pl Bo
Origin Root Layout To Eq Entry Active L AtCall HandleCall(FieldCall & HeadCall)MsgBeforeTab TabBound Time Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Entry))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
assert(Cells:YdJ frame)by(apply YkS;rewrite <-(proj2 Mc);apply(Yca call frame _ Mc(proj1 Layout));[lia|reflexivity|lia|reflexivity]).
assert(Ext:w2n msg+176<=scratchStart)by lia.
assert(PreCalls:forall q name xs u p loc sh r z,
Yyh name=true ->name<>strlit "memcpy" ->Y00 q name=true ->
YJ q name xs ->reached YaF call q u ->QJ.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->Yaf r ->YD sub frame ->
scan sub ->scan z /\forall a,YiS pl bo a ->memory z a=memory sub a).
{ intros q name xs u p loc sh r z W NoCopy Outer H V En sub Ex Out Ac Reg.
pose proof(YbQ YaF call q u name xs p loc sh V H En)as Reach.
fold sub in Reach;pose proof(YaN _ _ _ _ Reach)as Clock;rewrite Ex in Clock;cbn[snd]in Clock.
destruct(decide(name=strlit "compute_jumpdests"))as[->|OtherName].
{ pose proof(Yn _ _ _ _ _ _ Global V)as Seen.
assert(TimeU:lower<=clock u).
{ pose proof(evaluate_clock _ _ _ _ Ex);unfold sub in *;cbn[set_locals dec_clock set_clock clock]in *;lia. }
pose proof(YcUc start u q xs lower M(Yad _ _ _ D)U P H Seen TimeU)as Arena.
exact(Yfvg u z xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen)Arena En Ex Out Reg(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))Pl Bo). }
pose proof(Yn _ _ _ _ _ _ Global V)as Seen.
pose proof(YbQ q u q u name xs p loc sh(reached_root _ _)H En)as Called.
refine(YfQr u z lower q name xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen)W NoCopy OtherName H En Ex Out ltac:(lia)Reg
(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))Pl Bo _ _).
{ intros witness_state o1 t AtW Rw Fw Tw Gw.
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry(Yn _ _ _ _ _ _ V(Yn _ _ _ _ _ _ Called AtW))))as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read witness_state pl D Origin Rel NibOrder)as(nib & Nw & Bound).
destruct(proj1(proj1 Gw))as(hp & os & fs & ws0 & Ptr & Al & Max & BsRoom & TxRoom & FenceRoom & MsgRoom & FirstRoom & _).
pose proof(YlI bs ltac:(lia))as KeyStart.
exact(YeNs input ctxt s0 k witness_state t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o1 D
(Yn _ _ _ _ _ _ Root Rel)Nw Bound Sponge PlBs ltac:(lia)BoArr FloorBound ltac:(lia)BufEnd Pl Bo U P Rw Fw Tw Gw). }
intros inner g argv a b0 locals0 sh0 o0 t0 Leaf NonEmpty It Hc Ec callee R Good Budget Gr.
pose proof(Yn _ _ _ _ _ _ Called It)as FromCall.
pose proof(Yn _ _ _ _ _ _ V FromCall)as Nested.
pose proof(YbQ YaF call inner a g argv b0 locals0 sh0 Nested Hc Ec)as Re.
destruct(decide(g=strlit "sk_make"))as[->|NonKey].
{ pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry Nested))as After.
exact(YeNp a t0 argv b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root After))
(wrapper_path_key input ctxt s0 k lower Yax after msg packet inner a D Origin After)
PlBs KeyBo KeyArr ltac:(lia)Ec R Good Gr). }
destruct Leaf as[Leaf|(FnSet & SetSite)].
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0 & Member & Eq0);apply bool_decide_spec in Eq0;subst g0.
cbn[map List.In]in Member;intuition congruence. }
destruct SetSite as[tab Shape].
destruct(decide(tab=transaction_code))as[->|OtherTable].
{ subst inner g;destruct Hc as[_ <-].
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry Nested))as After.
exact(YeNc start a t0 b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M
(Yn _ _ _ _ _ _ Root After)
(wrapper_path_key input ctxt s0 k lower Yax after msg packet _ a D Origin After)Ec R Good Gr). }
assert(ColdOrWarm:((tab=QfT.Ysz \/tab=block_reads) /\YbFN a bs) \/
tab=warm_addresses \/~YbFN a bs).
{ destruct(classic(YbFN a bs))as[Low|Away];[destruct tab;intuition congruence|auto]. }
destruct ColdOrWarm as[(ReadTable & Low)|Rest].
{ subst inner g;destruct Hc as[_ <-].
exact(YeNb a t0 tab b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Global Nested))ReadTable Low Ec R Good Gr). }
exfalso;assert(NoWarm:tab<>warm_addresses).
{ intros ->;subst inner;apply(YaPP q name xs W Outer H).
exact(YaqW u a name xs p loc sh(proj1(path_mapped _ _ _ _ Mc V))W En It). }
destruct Rest as[Warm|Away];[contradiction|].
assert(ReadTable:tab=QfT.Ysz \/tab=block_reads)by(destruct tab;intuition congruence).
assert(Primary:YWz q=true).
{ pose proof(Yb4Z call u frame msg bs q name xs(proj1 Mc)Active
(Yca call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl)L AtCall V H)as Cold.
change(Yb6q q=false)in Cold;unfold Y00 in Outer;rewrite W,Cold in Outer.
destruct(bool_decide(name=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
destruct(YWz q);auto;discriminate. }
apply Away;subst inner;exact(YdNr call u a frame msg bs q name xs p loc sh _(proj1 Mc)Active
(Yca call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl)L AtCall V H Primary En It ReadTable).
}
split;[exact PreCalls|].
intros gate AtGate.
assert(Dom:memaddrs call(frame+n2w 112)%w)by exact(Yca call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl).
assert(Keep:forall a,Y6Y frame msg w a ->memory gate a=memory call a).
{ refine(proj2(Yfp2 call gate frame msg w bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns Mc Active(proj1 Layout)Cells Ext ltac:(lia)_ Live _ AtGate)).
- left;left;right;auto.
- intros qs fn argv Query HereQ us b1 l1 sh1 o1 t1 Seen(Gr & Words)Equery RunQ FlowQ.
unfold Ycfx in Query;apply orb_true_iff in Query as[Creation|Primary].
{ pose proof(Yb4Z call us frame msg bs qs fn argv(proj1 Mc)Active Dom L AtCall Seen HereQ)as Bad;congruence. }
destruct(Ydsx call us frame msg bs qs fn argv(proj1 Mc)Active Dom L AtCall Seen HereQ Primary)as(ptr & NamedQ & LoQ & HiQ).
pose proof(path_mapped _ _ _ _ Mc Seen)as Mu.
pose proof(YbQ YaF call qs us fn argv b1 l1 sh1 Seen HereQ Equery)as Inside.
pose proof(YaN _ _ _ _ Inside)as ClockQ;rewrite RunQ in ClockQ;cbn[snd]in ClockQ.
assert(AcQ:YD(set_locals l1(dec_clock us))frame).
{ unfold YD;change(FLOOKUP(globals us)(strlit "ev")=Some(ValWord frame));rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mc)dispatch_keeps_ev Seen));exact Active. }
assert(SQ:scan(set_locals l1(dec_clock us))).
{ exact(Yyt us(set_locals l1(dec_clock us))bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mu eq_refl eq_refl eq_refl eq_refl
ltac:(left;left;right;auto)Gr). }
destruct(Yc4B qs fn argv Primary HereQ)as(WQ & NoCopyQ & OuterQ).
split;[exact(proj1(PreCalls qs fn argv us b1 l1 sh1 o1 t1 WQ NoCopyQ OuterQ HereQ Seen Equery RunQ FlowQ AcQ SQ))|].
destruct(Yc4y qs fn argv Primary HereQ)as(NameQ & ->).
destruct(Ycvk us fn b1 l1 sh1 ptr(strlit "recipient")(proj1 Mu)NamedQ NameQ Equery)as(_ & KeyQ).
assert(SlotQ:Yj(set_locals l1(dec_clock us))msg 152=Word w).
{ unfold Yj;change(memory us(msg+n2w 152)%w=Word w);rewrite Words by(right;now left).
exact FieldCall. }
destruct(proj1(proj1 SQ))as(hq & osq & fsq & wsq & _ & _ & MaxQ & BsEnd & TxEnd & FenceEnd & MsgEnd & QEnd & _).
pose proof(YlI bs ltac:(lia))as KeyStart.
assert(Frames:forall a,Y6Y frame msg w a ->memory t1 a=memory us a).
{ refine(YeTb input ctxt s0 k us t1 lower qs fn _ b1 l1 sh1 o1 frame w bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first ptr D M
(Yn _ _ _ _ _ _ Global Inside)Mu Primary HereQ Equery KeyQ LoQ HiQ
(proj1 Layout)SlotQ ltac:(lia)Ext Sponge PlBs ltac:(lia)BoArr FloorBound ltac:(lia)BufEnd
Pl Bo KeyBo KeyArr ltac:(lia)U P _ _ _ RunQ FlowQ ltac:(lia)SQ).
- intros inner0 u1 Rel;exact(wrapper_path_key input ctxt s0 k lower Yax after msg packet inner0 u1 D Origin
(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry(Yn _ _ _ _ _ _ Inside Rel)))).
- intros u1 Rel;exact(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read u1 pl D Origin
(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry(Yn _ _ _ _ _ _ Inside Rel)))NibOrder).
- intros u1 o2 t2 Rel _ _ _;exact(YeNt start after depth u1 frame(proj1 M)
(Yn _ _ _ _ _ _ Root To)Eq Layout(Yn _ _ _ _ _ _ Entry(Yn _ _ _ _ _ _ Inside Rel))). }
intros a Member;exact(eq_trans(Frames a Member)(Words a Member)). }
exists w;unfold YzE,Yj in *;split;[|split];
rewrite Keep by(unfold Y6Y;auto);assumption.
Qed.

Lemma gate_ownership {F}(s:state 64 F)bs tx msg fence first owns
(base:word 64->N->Prop) (bo arr packet stop:word 64):
YZ s bs tx msg fence first owns ->
(forall b len,base b len ->owns b len) ->
owns(YE bs)(Yc5(YE bs)arr) ->
owns packet(w2n stop-w2n packet) ->
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr ->
YZ s bs tx msg fence first
(Yag(fun b len=>base b len \/ (b=bo /\len=Yc5 bo arr))packet stop).
Proof.
intros(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & Bl & Tr & Wa & (Gr & Distinct) & ND & Bounds)
Sub Big Pack Low High.
exists hp,os,fs,wm;do 13(split;[assumption|]);split;[split;[|exact Distinct]|split;[exact ND|]].
- intros r Ir;destruct(Gr r Ir)as(Ready & Avoid);split;[exact Ready|].
intros b len c l[[Base | (-> & ->)]|(-> & ->)]Seg.
+ exact(Avoid _ _ _ _(Sub _ _ Base)Seg).
+ destruct(Avoid _ _ _ _ Big Seg);unfold Yc5,YS in *;[left|right];lia.
+ exact(Avoid _ _ _ _ Pack Seg).
- intros b len[[Base | (-> & ->)]|(-> & ->)].
+ exact(Bounds _ _(Sub _ _ Base)).
+ pose proof(Bounds _ _ Big);unfold Yc5 in *;lia.
+ exact(Bounds _ _ Pack).
Qed.
End QaQN.

Module QaEm.
Import QdZ Qan.
Import QaQN QgA QaR QaN Qai QhK QP6.
Import QKV QsF.
Import QWB Qkj Qaeh Qaa7 Qbg.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QaNE QwC.
Import QaIZ QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QaHG QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).

Definition initial_dispatch_sites(after:S) (frame:word 64):=
(forall depth,reached Yax after YaX depth ->
Yx depth=Yx after ->
~(exists te,Yj depth msg 8=Word te /\Yj depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->
reached YaX depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YD call frame ->Data frame call ->
Data frame y /\forall w,Yj after frame 168=Word w ->YzE after msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
forall a,Yit frame msg w a ->memory y a=memory x a).

Theorem initialized_dispatch_sites input ctxt s0 k(after last:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(YE bs)+52<=w2n bo ->
w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after frame ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns(YE bs)(Yc5(YE bs)arr) ->
owns packet(w2n stop-w2n packet) ->
mapped after ->YG frame ->Yj after frame 112=Word msg ->
Yc8 after frame msg ->Ysb after msg bs ->
YOT after msg stop ->w2n stop<=scratchStart ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
owns fence(w2n first-w2n fence) ->Data frame after ->
initial_dispatch_sites after frame ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link(w & Ev & Slot & Handle)Recipient(w' & Target & Floor & Msg & Bound)
Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as <-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:YD depth frame)by(unfold YD;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:YdJ frame)by(apply YkS;rewrite <-(proj2 Md);
apply(Yca depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:Yj depth frame 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Facts:Ysb en msg bs /\Yj en frame 168=Word w /\YzE en msg w).
{ refine(Ydsy depth en frame msg bs w Md Cur Cells Rec DepthLink _
ltac:(unfold Yj;rewrite Mem;exact Slot)_ Floor ltac:(lia)_ Entry).
- destruct Recipient as(ptr & Low & High & Src & Dest);exists ptr;unfold Yj in *;rewrite Mem;auto.
- unfold YzE,Yj in *;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(YaAE depth x q args(proj1 Md)Visit Here)Same)as Copy.
pose proof(YbQ YaX depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ To Inside)as Hit.
pose proof(YaN _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,Yj depth msg 8=Word te /\Yj depth te 152=Word(n2w 0)).
{ intros(te & Env & Zero).
pose proof(YafO depth x frame msg te q(proj1 Md)Cur
(Yca depth frame 112 Md Rec ltac:(lia)eq_refl)DepthLink Env Zero Visit)as Bad.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in *.
assert(Ac:YD c frame)by(unfold YD;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));
rewrite(f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
after c Rec Region M(f_equal snd Copy) (YbN _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit)_ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia)Ac Prior)
w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0 & Slot0 & Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables & Cat) & Sep).
pose proof Tables as(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & _).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia)BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite <-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia)ltac:(lia)Origin Root Layout To Same Entry Active
(proj1(proj2(proj2(proj2 Init))))Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock)
(conj(conj Small Cat)Sep))gate AtGate).
Qed.
End Tail.
End QaEm.

Module QaM5.
Import QbZx QSR Qalh QaZc Qj8 QaD.
Import QaPx QaEm QN6 QLQ QDi Q3u QSP QrW QbI Qiu Qbr QcZ Qac.
Import QdZ Qan.
Import QaQN QgA QaR QaN Qai QhK QP6.
Import QKV QsF.
Import QWB Qkj Qaeh Qaa7 Qbg.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QaNE QwC.
Import QaIZ QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QaHG QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition journal_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycy call ->Yx call=Yx after ->
(exists depth,reached Yax after YaX depth /\Yx depth=Yx after /\reached YaX depth Ycy call) ->
YD call frame ->YzE after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env /\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YEZ head Yl3 written 20 24 second ->Yyf head second upper 20 24 ->Data frame head ->YSS call head written ->
reached Ycy call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaU r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last.

Theorem delegation_from_journal_loop(after:S)frame:
mapped start ->reached QG.entry_call start Yax after ->
YG frame ->Ysb after msg bs ->
YOT after msg stop ->Yc8 after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n log+YH<=w2n tx ->
journal_authorization_loop after frame ->
delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live & Fee & Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(YaAE depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
pose proof(YbQ YaX depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y7g=Some(ValWord msg)).
{ apply(YeC call frame 112 msg Active(Yca call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:Ysb call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold Yj in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=Ydq raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(YbCs call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc(proj1 Live)Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & CountKeep & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names & Dom & Byte & (hp & h & P & Q & Le) & Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns(proj1(proj1(proj1 Live)))
Region H Q Le _ _ Dom Byte _ LogBefore CountKeep Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region
(YP _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
Qed.
End Tail.
End QaM5.

Module Qalz.
Import Qalh Qac.
Import lemmas.
Import QAw QSR QIR QMY QrK Qj8 QaD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpM QY QT Qah Qb1 Qkj QU Qns Qyc Qc5 QbC Qce QZ Qap Qbg QhX QaE Qfn QaV QQ QaQ QdH Qfc QuT Q7n QyY Qab Qbq Qjn QAE QeG Qao QJ QaW Qbv Qag Qm9 Qes QhK Qft Qaa QaR QN QG QdE Qad Qbl QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa10 QatF QadI QCc Qno Qtf QrF Qae.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+YH<=w2n tx.

Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation D:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma same_journal(s t:S):
YZ s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
Yep tx log s ->YoW s tx fence ->
Yep tx log t /\YoW t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee St.
pose proof Gr as(hp & old & fresh & warm & Ptr & _).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
assert(Top:Yo t hp)by(unfold Yo;now rewrite Gl).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl)Fee St).
intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.

Theorem depth_replay(after depth finish handler:S)v:
YZ after bs tx msg fence first owns ->
Yep tx log after ->YoW after tx fence ->
reached Yax after YaX depth ->
Yx depth=Yx after ->
mapped depth ->YD depth ev ->YG ev ->YdJ ev ->
D depth ->owns fence(w2n first-w2n fence) ->
evaluate(YaX,depth)=(Ydq true v,finish) ->
lower<=clock finish ->Yl handler=Yl finish ->
(forall site f args x body ls rt o y,YDU f=true ->YJ site f args ->
reached YaX depth site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->J call ->J y) ->

Yep tx log handler /\YoW handler tx fence.
Proof.
intros Gr Fee St Hit Eq M Active Rec Cells Data Own Run Cut Same Calls.
pose proof(same_journal after depth Gr Own Eq(YbN _ _ _ _ Hit)
(Qbg.reached_byte_order _ _ _ _ Hit)Fee St)as Seed.
destruct(depth_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
Bound depth finish _ M Active Rec Cells(conj Data Seed)Own Run ltac:(simpl;auto)Cut Calls)as(F & Links & Stored).
refine(same_journal finish handler(proj1(proj1(proj1 F)))Own _ _ _ Links Stored).
- exact(f_equal Yx Same).
- exact(f_equal memaddrs Same).
- exact(f_equal be Same).
Qed.
End Depth.
End Qalz.

Module Qa7x.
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
Import QbX QY QNj QLt QZ QaD QrK Qj8 QK9 QNM QN Qaq Qar QaO Qad QaT QcC.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.


Import QIR Qbo QaR Qub QOx.
Lemma YaG9 {F}(e site:state 64 F)bs tx log msg fence first hp top owns:
YZ e bs tx msg fence first owns ->
table_heap_frame e site hp top ->w2n log+YH<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
Yep tx log e ->Yep tx log site.
Proof.
intros Group[H Last Al[Grow _]Bs Ts D B Keep]Below Key(Links & OldJournal).
pose proof Group as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(Yl8 e h hp Ptr H)as Eq;subst h.
split.
- refine(YaJh e site bs tx msg fence first hp top owns hp 0 Group H Last Grow ltac:(lia)
(or_intror eq_refl)Bs Ts D B _ Links).
intros x Bound _;exact(Keep x Bound).
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj site(YgA log i)off=Yj e(YgA log i)off).
{ intros i off Lt Fit.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(YaCN e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(YAV e hp r b len T Seg)as(L & _ & Upper).
unfold YA in In;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qa7x.

Module Qa8M.
Import QgD QXp.
Import panLang.
Import asm.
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


Import QcH QlV QjB QeW QaG QaR.

Import Qos Qah Qa2 QU Ql8 ProtectedGlobal QalP QQ QY QdL Qan.
Import pan_commonProps.


Import Qaf8 QEJ QatL.
Import list.


Import QaHc Qaua Qbf QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaGv QaJH QaGt QaCC Qak6 QAE QdH QaE Qai Qap Qa2 ProtectedGlobal Qah Qfo QU QaB QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import Qtf QaMQ QaTT.
Import Qas QT QdI QQO QG7 QuV QaV QQ Qab Qd7 Qao QJ QaFq QaOM Qabi QcU QN Qaq Qad Qam Qak6 QcC.
Open Scope N_scope.

Import alignment.

Import QasL QalQ Qb9 Qaoq QaS Qpa QOx Qaf8.


Import Qafm Qav Qj8 QTO QhJ Qabi.
Local Example restore_keeps_ev:
call_global_check(strlit "ev")(preserves_key(strlit "ev")9)(Yh guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem replay_handler_cache(start h t:S)child msg bank rv bs pl rows n bo arr tx log buf address fence first floor packet:
mapped h ->YG child ->YD h child ->Ya h(strlit "msg")msg ->
Ya h(strlit "prep_reservoir")bank ->
Yau h ->YbH bs tx log bo arr floor ->
YjE h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->
cache_journal_clear h bs arr tx log ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->
process_cache_exit start h bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Mh Fr Ev Msg Bank Links Bounds(prior & Live & Floor)Clear Eval Init.
destruct(Yahu h t _ Eval)as(err & Err).
destruct(Yaea h t _ Eval)as(_ & EndRun);rewrite(proj2 cleanup_order)in EndRun.
destruct(YaB journal_call Yw7 h t _ eq_refl EndRun)as(u & Call & Rest).
pose proof(YP _ _ _ _ Call Mh)as Mu.
assert(Both:process_cache_exit start u bs arr tx msg fence first packet /\YD u child /\locals u=locals h).
{ destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & value & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mh)Fn Look)as ->.
set(en:=set_locals ls(dec_clock h))in *.
split.
- apply(process_exit_frame start z(set_locals(locals h)z)bs arr tx msg fence first packet eq_refl).
refine(restore_process_cache start en z bs pl rows n bo arr tx log buf address msg fence first floor packet value prior
Mh(Yb8 h en eq_refl Links)Bounds(YHZ h en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)Floor _ Body _).
{ intros world item Cache Place b len Seg Up Late count i hp r N Lt Slot H Ready No.
exact(Clear world item(Yqb en h world item Cache eq_refl eq_refl eq_refl)Place b len Seg Up Late
count i hp r N Lt Slot H(YGK en h hp r eq_refl Ready)No). }
exact(process_exit_frame start h en _ _ _ _ _ _ _ eq_refl Init).
- split;[|reflexivity].
change(YD z child);unfold YD.
rewrite(YbD(strlit "ev")_(Ybw(strlit "ev")9)_ restore_keeps_ev en z _(proj1 Mh)Body).
exact Ev. }
destruct Both as((world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place &
(hp & Ptr & A & Cap & Low & Ready) & Gap & Apart & Tables) & Evu & Names).
assert(Keys:forall k,List.In k(map strlit["ws";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;pose proof handler_cache_keys_ok as Check;rewrite forallb_forall in Check.
exact(YbD k _(Ybw k 4)Yw7(Check k I)u t _(proj1 Mu)Rest). }
assert(Words:forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Lo Ne;refine(YaAj u t child msg bank err rv a Mu Fr Evu _ _ _ Lo Ne Rest);
unfold Ya;rewrite Names;assumption. }
pose proof Tables as(top & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory u a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite Yq in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(Yrp u t world bs lo hi(Yv item)Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+ exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(Yh4 u t hp hp world item Ready(N.le_refl _) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Reg Cell;pose proof(Ykw u hp world item Low Ready b len Reg)as Fit.
unfold YA in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold YS in MsgGap;lia.
+ split;[exact Gap|split;[exact Apart|]].
refine(Ybkp u t bs tx msg fence first owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)
Tables Region Ptr Top A(conj(N.le_refl _)Cap)_ Dom Byte Keep).
intros k[-> | ->];apply Keys;cbn;tauto.
Qed.
End Qa8M.

Module QaXg.
Import QcP.
Import Qag.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaA QgD Qas QY QT Qdd QdI QbOc Qa4d Qbr0 Qc5 QbC Qj7 Qan QZ Qap Qbxj QbKF Qko Qak Qbg QaE Qaj QaD QbK QaV QQ QeV Qmc Qab Qai Qbq Qdp Qbn Qd7 QdW Q3B Qaf Qao QJ QbPv Qac QAv Qb5i QbPX QW1 QcU Qic Qarc QhK Q7X QbYY QXv Qaa QN Qaq QG Qad Qbo QkD Qam QatN QdZ QcC.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.

Import QrF QaHG Qno QpP Q83 QlV QaA QaR Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.


Import QCc QRV QrE QD6 QbT Qbm QamX Qad Qae.
Import alignment.
Import lemmas.


Import QbPp QZB Qaiq Q3u.

Lemma YbBn(s en after:S)bs tx msg fence first packet stop h owns:
YaR s bs tx msg fence first owns ->
Y7s s bs tx fence ->
table_heap_frame s en packet stop ->table_heap_frame en after h h ->
Yc4 after tx.
Proof.
intros(p & _ & _ & _ & H & _ & _ & _ & Tx & Fm & Mf & Fp & _)Cold
[Ptr Top _[Mono _]_ _ Dom Byte Keep]
[Ph Th _ _ _ _ D B K].
pose proof(eq_trans(eq_sym H)Ptr)as EPtr;injection EPtr as <-.
pose proof(eq_trans(eq_sym Top)Ph)as EPh;injection EPh as <-.
pose proof(Yfgc s bs tx fence p Cold H ltac:(lia))as R.
pose proof(YGS s en tx p stop R H Top Mono Dom Byte ltac:(lia)Keep)as Mid.
exact(YGS en after tx stop stop Mid Top Th(N.le_refl _)D B ltac:(lia)K).
Qed.

Lemma Ybum(after call head:S)tx written:
Yc4 after tx ->Yx call=Yx after ->
memaddrs call=memaddrs after ->be call=be after ->
Yo call written ->w2n tx+72<=w2n written ->
YSS call head written ->Yc4 head tx.
Proof.
intros Rd Eq D B H Fit(_ & Dh & Bh & (hp & top & Hp & Ht & Le) & Keep).
pose proof(eq_trans(eq_sym H)Hp)as EHp;injection EHp as <-.
assert(Ha:Yo after written)by(unfold Yo;rewrite<-(f_equal snd Eq:globals call=globals after);exact H).
assert(R:Yc4 call tx).
{ refine(YGS after call tx written written Rd Ha H(N.le_refl _)D B Fit _).
intros a _;rewrite(f_equal fst Eq:memory call=memory after);reflexivity. }
exact(YGS call head tx written top R H Ht Le Dh Bh Fit(fun a Bound=>Keep a(or_introl Bound))).
Qed.
End QaXg.

Module Qbsm.
Import Qf3.
Import QbM QdJ.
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

Import Qa5W QmO QaOL QakC QcU QcC Qeb QabO.
Import Qa90 QaJp.
Import Qnq QaEM Qas QaA Qqa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QME QcH QlV Qno Qtf Qos Qh0 QN9 Q3v QcX.
Import Parameters.


Import Qa95 Qax7 Qb9 Qh5.
Definition cache_below(s:S)cut:=
forall world item,YaA s world item ->YbR s cut world item.

Lemma cache_below_seed(s:S)cut:Yo s cut ->cache_below s cut.
Proof.
intros H w i(h & Ptr & _ & _ & _ & Ready).
pose proof(Yc7 s cut h H Ptr)as ->;exact Ready.
Qed.

Lemma packet_lookup(start s t:S)hp top cut bs pl rows n bo arr tx log buf msg fence first packet
(other:word 64->N->Prop):
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
w2n bs<=w2n cut ->w2n cut<=w2n hp ->
(forall a,w2n a+8<=w2n cut ->memory t a=memory s a) ->
Ya50 s t bs tx msg other ->cache_below s cut ->
YZ s bs tx msg fence first other ->
YmE s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
cache_below t cut /\YmE t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Bound Span Mem Read Below More
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof(Below world item Live)as Old.
pose proof(YDK s t cut cut world item Old(N.le_refl _)Dom Byte W(fun a _=>Mem a))as NewCut.
assert(New:YaA t world item).
{ pose proof Live as(_ & _ & _ & _ & Low & _).
exists top;exact(conj Top(conj Al(conj(proj2 Grow)(conj Low
(YDK s t cut top world item Old ltac:(lia)Dom Byte W(fun a _=>Mem a)))))). }
assert(P:Yb7 t world bs).
{ destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Old as(_ & (_ & Slot) & Size & Room & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Room).
intros;apply Mem;lia. }
assert(Frame:forall X,YZ s bs tx msg fence first X ->
YZ t bs tx msg fence first X).
{ intros X RT.
pose proof(YhY s bs tx msg fence first other X More RT)as Both.
pose proof(Ycz8 s t bs tx msg fence first other _ hp top Both(fun _ _ O=>or_introl O)
H Read Top Al Grow BG TG Dom Byte)as Next.
exact(Yd4 t bs tx msg fence first _ X(fun _ _ O=>or_intror O)Next). }
split.
- intros w i Actual;destruct(live_cache_unique t world item w i New Actual)as(-> & ->);exact NewCut.
- split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qbsm.

Module Qc8y.
Import Qcb.
Import Qf3.
Import QbM QdJ.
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

Import Qa5W QmO QaOL QakC QcU QcC Qeb QabO.
Import Qa90 QaJp.
Import Qnq QaEM Qas QaA Qqa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QME QcH QlV Qno Qtf Qos Qh0 QN9 Q3v QcX.
Import Parameters.


Import Qa95 Qax7 Qb9 Qh5.

Import Qbsm QadI.
 
Lemma YhSx(s t:S)cut world item:
cache_below s cut ->YaA s world item ->YaA t world item ->cache_below t cut.
Proof.
intros Low Old New w i Actual.
destruct(live_cache_unique t world item w i New Actual)as(-> & ->).
destruct(Low world item Old)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit & _).
destruct New as(_ & _ & _ & _ & _ & W & Slot & B & Room & Base & Width & Stride & Min & K & N & O & _ & Body).
exact(conj W(conj Slot(conj B(conj Room(conj Base(conj Width(conj Stride(conj Min(conj K(conj N(conj O(conj Limit Body)))))))))))).
Qed.

Lemma Yfyz(s t:S)cut world item bs:
cache_below s cut ->YaA s world item ->Yb7 s world bs ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
cache_below t cut.
Proof.
intros Low Old(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Span & _)G Keep w i New.
pose proof Old as(h & _ & _ & _ & _ & Key & (_ & Field) & _ & Room & Ready).
pose proof New as(top & _ & _ & _ & _ & Key' & (_ & Field') & _ & _ & Ready').
rewrite G,Key in Key';injection Key' as <-.
unfold Yj in Field,Field';rewrite Eq in Field;injection Field as ->.
rewrite Keep in Field' by(rewrite Yq by(pose proof(w2n_lt bs);lia);lia).
rewrite Eq in Field';injection Field' as Addr.
assert(Word:forall j,j<=80 ->YMC t(Yv item)j=YMC s(Yv item)j).
{ intros j J;unfold YMC,Yj;rewrite Keep;[reflexivity| |];rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
assert(Id:i=item).
{ rewrite <-(Yqh t top i(YaO t top i Ready')),<-Addr.
rewrite <-(Yqh s h item(YaO s h item Ready))at 2.
unfold YAQ;repeat rewrite Word by lia;reflexivity. }
subst i;exact(YhSx s t cut world item Low Old New world item New).
Qed.
End Qc8y.

Module Qay9.
Import Qcb.
Import Qf3.
Import QbM QdJ.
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

Import Qa5W QmO QaOL QakC QcU QcC Qeb QabO.
Import Qa90 QaJp.
Import Qnq QaEM Qas QaA Qqa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QME QcH QlV Qno Qtf Qos Qh0 QN9 Q3v QcX.
Import Parameters.


Import Qa95 Qax7 Qb9 Qh5.

Import Qbsm QadI.

Import Qc8y QWB QhK Qan Qih QdZ Qcn Q3u QLQ QrW Qmd Qax Qah QQ Qbv Qag Qbg.

Definition auth_band(start:S) (bs a:word 64):=
w2n a+8<=w2n bs /\w2n YF<=w2n a /\Yho start a /\Ya9 start a.

Lemma auth_band_cases(start:S)bs pl bo frame msg tab a:
(YiS pl bo a \/auth_band start bs a) \/Yit frame msg tab a ->
(YiS pl bo a \/Yit frame msg tab a) \/auth_band start bs a.
Proof. tauto. Qed.

Local Example auth_ws:keeps_key(strlit "ws")Ynx Ycy=true.
Proof. vm_compute;reflexivity. Qed.

Lemma authorization_cache_bound(start after call head u:S)q ls bs arr tx msg fence first packet written:
mapped call ->Yx call=Yx after ->
Yo call written ->YSS call head written ->w2n bs<=w2n written ->
reached Ycy call q u ->
process_cache_exit start after bs arr tx msg fence first packet ->
(forall a,auth_band start bs a ->memory(set_locals ls(dec_clock u))a=memory head a) ->
cache_below(set_locals ls(dec_clock u))written.
Proof.
intros M Eq H(_ & _ & _ & _ & Words)Bound Path
(world & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live & _)Keep.
assert(G:globals call=globals after)by exact(f_equal snd Eq).
assert(Ptr:Yo after written)by(unfold Yo in *;now rewrite <-G).
refine(Yfyz after _ written world item bs(cache_below_seed _ _ Ptr)Live Place _ _).
- change(FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals after)(strlit "ws")).
rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 M)auth_ws Path)),G;reflexivity.
- intros a Lo Hi;rewrite Keep.
+ rewrite Words by(left;lia);now rewrite(f_equal fst Eq:memory call=memory after).
+ destruct Work as(Front & _ & (digits & Hp & Early) & nib & Nib & NibEarly).
split;[exact Hi|split;[lia|split]].
* intros d Hd;unfold Yo in Hp,Hd;rewrite Hp in Hd;injection Hd as <-;lia.
* intros k K;rewrite Nib in K;injection K as <-;lia.
Qed.
End Qay9.

Module QatG.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.


Import QrW QLQ.

Import SourceSemantics Parameters.
Import Qzv Q5V Qamv QalT Qes Qm9 Qfn Qiu QDi QbI QZ Qad Qae Qbg.

Import Qqw Qa3 QKu Q3N.

Import Qagl QAw QadI QatF Qap Qb1.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QME QDZ QaR QaG Qa9 QaA Qaq Qbf QaBa.
Section LoopRegions.
Context(start head:S) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=YkI written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex.

Local Definition Inv(s:S):=layout s /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA s msg) /\
Yh0 s written second /\forall a,watch a ->memory s a=memory head a.
 
Definition reserved_loop_live u:=Inv u /\Data u.

Theorem reserve_loop(s:S)fresh:
reserved_loop_live s ->YZ s bs tx msg fence first fresh ->
(YkI written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first fresh s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first fresh /\YbA s msg) /\
Yh0 s written second /\forall a,watch a ->memory s a=memory head a) /\
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end fresh ev addresses s.
Proof.
intros(((hp & a0 & b0 & X & H & A & Cap & Pair & Bound & Pre & Cov & RC & Idx) &
((RT & Cat) & Sep) & Tb & Wt) & _ & Rest)New.
split;[split;[|exact(conj(conj(conj New Cat)Sep)(conj Tb Wt))]|exact(conj(conj(conj New Cat)Sep)Rest)].
exists hp,a0,b0,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[exact Pair|split;[exact Bound|split;[exact Pre|split]]]]]].
2:{ exact(conj(YasP s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns fresh X New RC)Idx). }
intros h' os' fs' ws' H' O' R' W' Group'.
destruct RT as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _).
unfold Yo in Ptr,H';rewrite Ptr in H';injection H' as <-.
assert(Os:os=os').
{ apply(YuV s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(YuV s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws0=ws').
{ apply(YuV s h h msg _ ws0 ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws'.
exact(Cov h os fs ws0 Ptr O R W Group).
Qed.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YG ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Lemma reserved_loop_same s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
reserved_loop_live s ->reserved_loop_live t.
Proof.
intros M E D B(A & C);split.
- destruct A as(L & Gr & Pair & Words).
pose proof Pair as(h & a & b & Ptr & Al & Max & _).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:Yo t h)by(unfold Yo;rewrite Gl;exact Ptr).
split;[|split;[exact(Yyt s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+ refine(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h h Ex L(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+ exact(Yvn s t written second h h Pair Ptr Top Al ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
+ intros;rewrite Mem;auto.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Lemma reserve_forget s:reserved_loop_live s ->
authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch s /\Data s.
Proof.
intros((L & Rest) & Dat);exact(conj(conj(Ydit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Ex L)Rest)Dat).
Qed.
End LoopRegions.
End QatG.

Module Qbqc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Import QrW QLQ.
Import Qqw Qa3.
Import Base.
Import words alignment.
Import lemmas.
Import QU Qnf Q93 Qcr Qcw Qd9 Qa3 QdP QJ Qaf.
Import QLQ QaM Qtr Qavy Qam Qao Qqw.
Import Qagk QaC QaY Qiu QTF Qol Qro QT QQ Qab QN QZ Qac QaiF QYx QbT Qaq.
Import SourceSemantics Parameters.
Import Qcu QqG QbO Qlb Qf1 QfC QcI QaS Qdg.
Import QaN QG Qty QiB Qf9 Qdw QcA Qax Qc5 QaW Qaa Qae Qad.
Import Q5V QXd.
Open Scope N_scope.

Import Qazq.
Definition YbhS f:=YKo f &&negb(bool_decide(f=strlit "validate_authorization_checks")).
Lemma YbLr f:YbhS f=true ->
YKo f=true /\f<>strlit "validate_authorization_checks".
Proof.
unfold YbhS;intros W;apply andb_prop in W as(A & N);split;[exact A|intros ->;discriminate N].
Qed.






Import QbPn QbDF Qb3b.
End Qbqc.

Module Qaub.
Import Qbqc.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.


Import QrW QLQ.

Import SourceSemantics Parameters.
Import Qzv Q5V Qamv QalT Qes Qm9 Qfn Qiu QDi QbI QZ Qad Qae Qbg.

Import Qqw Qa3 QKu Q3N.

Import Qagl QAw QadI QatF Qap Qb1.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section loop.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=YkI written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).

Local Abbreviation Inv:=(authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch).
Definition cache_loop_live u:=Inv u /\Data u.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YG ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Lemma loop_live_same s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
cache_loop_live s ->cache_loop_live t.
Proof.
intros M E D B(A & C);split.
- exact(authorization_same_data head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch owned ordered s t M E D B A).
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Import Qazq QbPn QXd QaU QEY.





End loop.
End Qaub.

Module QavX.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.

Import QZB QaLY Qaz6 Ql2 QOx QbCU Qbx.
Open Scope N_scope.
Theorem YdFc {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret:
YZ s bs tx msg fence first owns ->
List.In row(YBg in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj s(YLr in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yc4 s tx ->(forall off,off=16 \/off=48 ->Yj t tx off=Yj s tx off) ->
Yc4 t tx.
Proof.
intros RT Rin Nrow Slot M T Kk V Run(hq & Hq & Rd)SlotK.
pose proof RT as(h1 & os & fs & ws & Ptr & Al1 & Cap1 & _).
pose proof(QOx.Yl8 _ hq h1 Hq Ptr)as E0;subst hq.
destruct(Yoy _ t h1 ret M Ptr Al1 Cap1 Run)as(_ & (top & Ht & At & Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(Rd off Hoff)as(kept & Sk & Ready).
destruct(YbAw off Hoff)as(spec & Tin & Eoff).
destruct(List.In_nth_error tx_rows spec Tin)as(j & Nj).
assert(Neq:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact I.
intros E;subst row;cbn in Nrow;lia. }
assert(Sp:Yj s tx(record_offset spec)=Word(Yv kept))by(rewrite Eoff;exact Sk).
exists kept;split.
- rewrite(SlotK off Hoff);exact Sk.
- apply(Yawl t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(YcXA s t bs tx msg fence first owns in_block row dst key value ret spec j kept h1 RT Rin Nj Neq Slot Sp
(YaO s h1 kept Ready)M T Kk V Run).
Qed.

Lemma YDq {F}(s t:state 64 F)tx:
Yc4 s tx ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yc4 t tx.
Proof.
intros(h & H & Rd0)Me Ge Dm Bm.
exists h;split;[unfold Yo;rewrite Ge;exact H|].
intros off Hoff;destruct(Rd0 off Hoff)as(r & Sl & Ry).
exists r;split;[unfold Yj;rewrite Me;exact Sl|].
exact(ready_frame s t h h r Ry(N.le_refl _)Dm Bm(fun b n c _ _=>f_equal(fun m=>m c)Me)).
Qed.
End QavX.

Module Qazu.
Import QIR QMY QSR Qalz QaD Qj8 Qaz.
Import QavX QZB Qaiq Qair QaCO.
Import Qcr QV7 Qbv QhN Qcv.
Import QatG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qqv Q7V Qbe Qag Qac QMe Qao QaW Qa2 Qah ProtectedGlobal Qajc Qvc QaN Qd7 Qadw Qam.
Import Qcp Qbr QfT QwC.

Import QQP Qafw QAw Qavz QadI QatF QG Qap QY QZ Qbg Qc5 Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaub Qzv Qagl Q3N QSP QKu.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example Ya7N:forallb(phrase_tree_check YuB account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.

Definition loop_rollback(bs tx log fence:word 64)(u:S):=
w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log /\w2n log+YH<=w2n tx /\
Yep tx log u /\YoW u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.

Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\Yc4 u tx).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall q g xs u p loc sh o t,Yaix q g ->g<>strlit "acct_empty" ->
reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Local Definition reader_plan(b:prog 64):=YeM(fun q=>YuB q ||Yk6 q) (phrase_tree_check YuB account_leaf 8)b.
Lemma getter_plan: reader_plan(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_read_body input ctxt s0 k(call z:S)body r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped call ->reader_plan body=true ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YG ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness & Calls).
set(Live:=fun s=>P s /\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0 & Rows0) & Trk);split.
2:{ intros First;destruct(Trk First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YDq s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }

assert(Atom:forall q u o v,YuB q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaU o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply Y2B in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post & TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+ destruct(YacD a A)as[tab ->].
destruct(YTh tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YP _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(YkU tab)(strlit "htab_set")(Ynp tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time
(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post & Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YJ q g xs ->
QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->Yaf o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post & Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbQ body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior & Track0).
destruct Prior as(((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0).
destruct(YcG u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(Y3g(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top & Top & Grow).
destruct(Y3f sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(YXs sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbD name _(Ybw name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top
(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbD _ _(Ybw _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA t msg).
{ exact(YHT sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as <-.
exact(YGS sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
* exact(Yvn sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
* pose proof(YvM sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YUv input ctxt s0 k sub t a v D Reach High Run).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbD _ _(Ybw _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
* refine(YwK sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YUv input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:YdX body call Live body).
{ refine(YZN body call Live(fun q=>YuB q ||Yk6 q) (phrase_tree_check YuB account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaN _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & B & _).
exact(Same s t Ms(Ydf no_reads YgZ a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(YbQ body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaN _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YaGc body call Live lower YuB account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow || contradiction.
Qed.

Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->List.In f loop_readers ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->
YJ site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YG ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness & Calls).

refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qcr.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End Qazu.

Module QaLy.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition YeX6(p:prog 64):=match p with
| panLang.Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority")
| _=>false end.
Local Example observe_recovery:Yave YeX6=true.
Proof. vm_compute;reflexivity. Qed.
Local Example recovery_ws:keeps_key(strlit "ws")Ynx YkB=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ya75 input ctxt s0 k(x t:S)site args b ls rt o hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->Yaf o ->Yo entry hp ->w2n hp<=w2n Yy ->
(forall a,w2n YF<=w2n a ->Yho start a ->w2n a+8<=w2n hp ->memory t a=memory entry a) /\
(forall a,scratchStart<=w2n a ->memory t a=memory entry a) /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws").
Proof.
intros D start G Here Enter entry Run Fin H Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Mark:YeX6 site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(YaxG start x YeX6 site M(Yad _ _ _ D)
(YGk _ _ D)observe_recovery Mark G)as(digits & Hp & W & _).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(YbQ _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YkB)in Id;subst b.
split;[|split].
- intros a Sp Dig Hi.
assert(Al8:YaG(w2n a+8)(globals entry))by(exists hp;auto).
refine(YdQw start entry a digits M(Yad _ _ _ D)Re Al8 Sp(Dig _ Hp)_ o t Run ltac:(destruct o;[exact Fin|exact I])).
intros q u Path;rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(proj1(path_mapped _ _ _ _ M Re))
(eq_refl:keeps_key Yg3 YJm YkB=true)Path));exact W.
- intros a High;exact(YgH YkB entry a Cx(YdAU input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _)
(Qbw.checked_callee _ _ _ _ _ _ Cx Enter)o t Run).
- exact(Yao _ _(proj1 decoder_keeps_ws) (_,entry)Cx recovery_ws _ _ Run).
Qed.
End QaLy.

Module Qbsn.
Import Qazu Q0t Qa2 Qj8 QaD QIR QMY Qaz.
Import QavX QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)YkB=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_rollback input ctxt s0 k(x t:S)site args b ls rt o bs pl tx log msg fence first written second(owns:word 64->N->Prop) :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->Yaf o ->
owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
YZ entry bs tx msg fence first owns ->Yh0 entry written second ->
loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb(BSKey & KeyLog & LogTx & Fee & St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbQ _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(Ya75 input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YkB)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YOq _ _ _ _ Re)(Yad _ _ _ D)).
pose proof(YvM entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(Yv(auth_row written a0))with written in L;lia. }
destruct(YaJU entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(YZo o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(YaQV entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)
ltac:(lia)BSKey KeyLog KeyOwn Pre RT H Ht Sp1(Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx
(YbD _ _(Ybw _ 8)_ recovery_count entry t _(proj1 Me)Run)Fee St).
Qed.
End Qbsn.

Module QdI9.
Import QdJ Qanl.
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

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QWm Qes Q6V QqU.
Import Qdp Qd2 Q6f QMW Qfn Qagv QakT QhX.
 
Theorem YiSM {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:
YcF s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->
List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns warm ->List.NoDup(map Yv warm) ->
YzQ s hp parts records zones msg ->owns msg 176 ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
Yj s msg 152=Word dst ->
(forall row,List.In row warm ->Yv row=dst ->Yay s hp row) ->
Yb5 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
exists top later,let more:=Yvu parts hp top in
w2n hp<=w2n top /\YoA hp parts records zones more records zones /\YcF t top dir more records zones /\
YzQ t top more records zones msg /\List.Forall2(YaP t msg)message_access_rows later /\
YcS t top owns later /\(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(forall b len a,Yea s hp dir parts records zones b len ->YA b len a ->memory t a=memory s a).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong(Fit & Query)M T K V Run.
pose proof(YaiY s hp parts records zones msg Heat warm Bind(fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & _);change(Yj s msg 152=Word(Yv item))in S;
change(Yas item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->Yv item<>Yv r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
assert(Q:forall x,Yct key(Yas item)x ->exists b len,Ymx owns rest b len /\YA b len x).
{ rewrite Bytes;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(Ya6s s t hp owns item rest key value dir parts records zones ret M ltac:(congruence)K V Q ltac:(congruence)
Ne Bounds Dir A Max(Strong item(or_introl eq_refl)(eq_sym Addr))Gr Sep Run)
as(top & arrays & Ptr & Al & Span & Final & Growth & New & Group & SepNew & ReadCells & Keep).
assert(WordFrame:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(YaP t msg)message_access_rows(Ydt item arrays::rest)).
{ apply(YSN t msg _[]item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
exists top,(Ydt item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame ReadCells)))]]]].
split;[exact(YVE hp _ _ _ _ _ _ _ _(proj1 Heat) (proj2(proj2(Bounds _ _ Msg)))Growth)|].
exists(Ydt item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.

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
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qem.
Import QAH QON.
Import QbT QWm Qes Q6V QqU.
Import Qdp Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import words alignment.
Import Qakz Qfv Qar Qa4 Qaq QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Import QYu QUb QaG.
Import Q8e QbT QxM.
Import Qamr QajE Qcd.
Import Parameters.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Open Scope N_scope.



 
Theorem YiSL {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:
Ywj s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
YbA s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Yj s msg 152=Word dst ->
(forall h target,Yo s h ->Ybb s h target ->Yv target=dst ->Yay s h target) ->
Yb5 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(Ywj t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X /\YbA t msg) /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros(RunTables & Catalog)Index Bo To Fence Slot Strong Query M T K V Run.
destruct(YgZ9 s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final & Frame).
split;[|exact Frame].
set(extra:=fun(top:word 64)parts records zones=>(Ycr parts records zones packet bytes /\YzQ t top parts records zones msg) /\
(forall b len,Yea t top dir parts records zones b len ->X b len)).
assert(After:YSj t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h ps rs zs=>extra h ps rs zs /\YbA t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto))as Global.
refine(Yd2H s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep((Packet & Heat) & Cov).
destruct(YfhZ s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx
(fun r I=>proj1(proj1 Group r I)))as(Bounds & warm & Bind & Unique & Gr).
set(ext:=Yd4B owns msg old fresh index)in *.
destruct RunTables as(h & os & fs & ws & H & A & Max & _);unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
assert(Q:Yb5 20 ext key).
{ split;[exact(proj1 Query)|intros a W;destruct(proj2 Query a W)as(b & len & O & C);exists b,len;split;[left;exact O|exact C]]. }
destruct(YiSM s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat
(or_intror(or_introl(conj eq_refl eq_refl)))Bounds Slot(fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))
Q M T K V Run)
as(top & later & Grow & Step & EndDir & Heated & BoundRows & NewGroup & Keep & ReadCells).
exists top,(Yvu parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r & [->|I] & Piece)]].
+ now left.
+ now left.
+ right;right;now left.
+ right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(YbNT s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(YvN s t hp top dir parts(Yvu parts hp top)records zones Dir
(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
refine(Ydz5 t msg top index later _ _ BoundRows(fun r I=>proj1(proj1 NewGroup r I))_).
+ now rewrite Global.
+ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+ intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h & ps & rs & zs & old & fresh & index & H & D & B & Tx & Group & Rdy & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heated & IX) & Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End QdI9.

Module Qc8z.
Import QaJY.
Import Qiu QDi QxQ.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Import QaBa Qax6 QaiX QOx QauS Qmy Qacp QX0 Qh5 Qbm QmF QON QjS QcV Qcb Qbf QbW Qix QPS.
Open Scope N_scope.


Import Q2L QcMY Qe0 QdI9 QbW Qzv Q3N QdJ Qix.
Theorem Yf1W {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (dst key value:word 64)ret:
mapped s ->
YkI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->
YbA s msg ->
YZ s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
Yj s msg 152=Word dst ->Yj s dst 72=Word(n2w 0) ->
w2n key+20<=dimword 64 ->
(forall x,Yct key(20)x ->exists b len,Kx b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YkI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex /\
(registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns /\YbA t msg) /\
YZ t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\
(forall b len a,owns b len \/Kx b len ->YA b len a ->memory t a=memory s a) /\
(forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\
Yj t dst 72=Word(n2w 0).
Proof.
intros M Lay Ix KR Sub Slot Free Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp & a0 & b0 & X & H & Al & Cap & Group & Bound & Pre & Cov & RC & IxCov).
assert(GroupB:YdC s hp(Yr7 Yl3 written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R & Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YaB8 s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>Ymx owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:YZ s bs tx msg fence first K)by exact(Yp6 s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)
by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,Yct key(20)x ->exists b len,K b len /\YA b len x).
{ intros x W;destruct(QK x W)as(b & len & Kb & C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(YasP s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).

assert(Strong:forall h target,Yo s h ->Ybb s h target ->Yv target=dst ->Yay s h target).
{ intros h target P R E;apply(YeBF s h target R);now rewrite E. }
destruct(YiSL s t X bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first dst key value ret K RCK Ix
(OwnsK _ _ Bo)(OwnsK _ _ To)(OwnsK _ _ Fo)Slot Strong(conj Fit QKK)M T Kk V Run)as((RCt & Ixt) & FrK).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof KK as(h1 & os & fs & wl & Ptr & _ & Lim & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & Bl & Tl & Wl & GK & ND & Bnd).
pose proof(Yl8 s h1 hp Ptr H)as E1;subst h1.
assert(G:YcS s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R & A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }

inversion Wl as[|spec item tail rest Fields Rest];subst wl.
destruct Fields as((_ & SlotI) & Dw & _).
change(Yj s msg 152=Word(Yv item))in SlotI;change(Yas item=20)in Dw.
assert(Ai:Yv item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(It:List.In item((os++fs)++item::rest))by(apply in_or_app;right;now left).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yv item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yat(fun c k=>c=base /\k=bytes)item ->
YA base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(YjU s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(YbTR item bq nq Ap)Cc). }

assert(Q:forall x,Yct key(Yas item)x ->exists b len,Ymx K((os++fs)++rest)b len /\YA b len x).
{ rewrite Dw;intros x W;destruct(QKK x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(YbKg s t hp K(os++fs)item rest key value ret M Ti Kk V ND Bnd Q ltac:(congruence)H Al Cap(Strong hp item H Ri Ai)GK Run)
as(top & arrays & Ht & At & (Sp1 & Sp2) & Origin & Rm & G2 & _).
set(mv:=Ydt item arrays)in *.
assert(Am:Yv mv=dst)by exact Ai.
pose proof(YaO t top mv Rm)as Rmv.
assert(Fown:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(YbJE s t bs tx msg fence first owns X hp os fs(item::rest)item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv
(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0 & parts & records & zones & old & fresh & index & HPcat & _ & Block & Txw & Group2 & _ & _ & Name & _ & _ & Ready & IxAp & _).
pose proof(Yl8 s h0 hp HPcat H)as E3;subst h0.
assert(Gz:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false))
by exact(YA5 s t ret M Run(Yae false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaO s hp index Ready)as(Bi & Wi & Si & Rix).
destruct(Ycu s hp _ _ _ _ Rix Bi Si(Yv index)88(or_introl(conj eq_refl eq_refl)))as(H88 & _ & Hh).
assert(Apx:Yat(fun c k=>c=Yv index /\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.

exact(proj2(Ix hp index H Name Ready(Yv index)88(or_introl(conj eq_refl eq_refl)))(item::rest)item c k Wl(or_introl eq_refl)Ri Sg). }
assert(Hd:YPU s t(Yv index)).
{ intros c Cc;exact(Keep(Yv index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(YbDj s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:YdC t top(Yr7 Yl3 written)[auth_row written a0;auth_row second b0]).
{ apply(YwA s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaO s hp r(proj1(proj1 GroupB r Ir)))as(Br & Wr & Sr & Rr).
destruct(Ycu s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88 & L24 & Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(I2:List.In mv((os++fs)++mv::rest))by(apply in_or_app;right;now left).
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yat(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(YbLK s t t hp top X[auth_row written a0;auth_row second b0]mv Yl3 written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:YZ t bs tx msg fence first owns)by exact(Yd4 t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(YasP t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yd7 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(YbM8 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+ destruct(Bound base len Xb)as(B1 & B2 & B3);split;[exact B1|split;[exact B2|lia]].
+ destruct Rmv as(Bm2 & Wm2 & Sm2 & Rpm);exact(Ycu t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yd4 t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+ exact(YJ9 s t hp item key value ret Ri H Cap M Ti Kk V Run).
+ rewrite<-Ai;exact(YcDj t top _ _ _ _(proj2(proj2(proj2 Rm)))).
Qed.
End Qc8z.

Module QbuW.
Import QavX QZB Qaiq Qair QaCO.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import Qc8z.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_warm_mark(s t:S)key value ret Kx:
mapped s ->YG ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yj head tab 72=Word(n2w 0) ->
YZ s bs tx msg fence first Kx ->Yb5 20 Kx key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\Yc4 s tx ->live t /\Yc4 t tx.
Proof.
intros M Fr Sub Pl Bo Link Head Keys(Fit & Cover)T K V Run(((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).

assert(Slot:Yj s msg 152=Word tab).
{ unfold Yj;rewrite Wt by(right;left;right;left;reflexivity);exact Link. }
assert(Free:Yj s tab 72=Word(n2w 0)).
{ unfold Yj;rewrite Wt by(right;left;right;right;reflexivity);exact Head. }
assert(Step:forall R:word 64->N->Prop,YZ s bs tx msg fence first R ->
Lay t /\Scan t owns /\YZ t bs tx msg fence first R /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(forall a,w2n Yy<=w2n a ->memory t a=memory s a) /\
Yj t tab 72=Word(n2w 0)).
{ intros R RT.
pose proof(YhY s bs tx msg fence first owns _(proj1 Sc)
(YhY s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,Yct key 20 x ->exists b len,(Kx b len \/R b len) /\YA b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct(Yf1W s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ tab key value ret M L Ix Full Sub Slot Free Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(Yd4 t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|exact(conj High Warm)]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(YdFc s t bs tx msg fence first owns None(Build_record_table 152 20 24 4)tab key value ret(proj1 Sc)ltac:(now left)I Slot M T K V Run Rows0 _).
intros j J;unfold Yj;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(Ydcn t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YA;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Ykg|].
unfold YA;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ exact(eq_trans Warm(eq_sym Free)).
+ apply Mw;lia.
+ apply Mw;lia.
- refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)tab key value ret M Fr Sub ltac:(now left)I Slot T K V Run _ Data).
intros R _((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End QbuW.

Module QbZy.
Import QavX QZB Qaiq Qair QaCO.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_read_mark(s t:S) (block:bool)row dst key value ret Kx:
mapped s ->YG ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
List.In row(YBg(Some block)) ->
(if block then True else List.In(record_offset row)[8;24;40;56]) ->
Yj s(YLr(Some block)bs tx msg)(record_offset row)=Word dst ->
YZ s bs tx msg fence first Kx ->Yb5(record_key_size row)Kx key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\Yc4 s tx ->live t /\Yc4 t tx.
Proof.
intros M Fr Sub Pl Bo Link Member Off Slot Keys(Fit & Cover)T K V Run(((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).
assert(Step:forall R:word 64->N->Prop,YZ s bs tx msg fence first R ->
Lay t /\Scan t owns /\YZ t bs tx msg fence first R /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(forall a,w2n Yy<=w2n a ->memory t a=memory s a) /\
(forall h r,Yo s h ->Ybb s h r ->Yj s msg 152=Word(Yv r) ->
forall b len a,YV r b len ->YA b len a ->memory t a=memory s a)).
{ intros R RT.
pose proof(YhY s bs tx msg fence first owns _(proj1 Sc)
(YhY s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,Yct key(record_key_size row)x ->exists b len,(Kx b len \/R b len) /\YA b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct block.
- destruct(YfvA s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(Yd4 t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]].
- destruct(YhkV s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Off Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(Yd4 t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(YdFc s t bs tx msg fence first owns(Some block)row dst key value ret(proj1 Sc)Member Off Slot M T K V Run Rows0 _).
intros j J;unfold Yj;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(Ydcn t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YA;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Ykg|].
unfold YA;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_ & Sl) & _);change(Yj s msg 152=Word(Yv r))in Sl.
assert(E:tab=Yv r).
{ unfold Yj in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:YV r(Yv r)88)by(left;auto).
pose proof(YOw s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold YA;rewrite Yq by lia;lia.
+ apply Mw;lia.
+ apply Mw;lia.
- eapply(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some block)row dst key value ret M Fr Sub Member);[|exact Slot|exact T|exact K|exact V|exact Run| |exact Data].
+ destruct block;[exact I|];split;[|intros ->;change(List.In 16[8;24;40;56])in Off];simpl in Off;lia.
+ intros R _((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End QbZy.

Module QbxH.
Import QavX QZB Qaiq Qair QaCO.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import QbuW.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.

Import QaV4 QcT QfT QwC Qah QbZy.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).

Theorem loop_mark_site(x z:S)field body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yj head tab 72=Word(n2w 0) ->Yj head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached QG.entry_call start(YkU field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
QJ.entry_call x(strlit "htab_set")(Ynp field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->live call /\Yc4 call tx ->
(match field with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key /\YZ call bs tx msg fence first Kx /\Yb5 20 Kx key
end) ->live z /\Yc4 z tx.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Hint.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set") (Ynp field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(YA0 x field body ls rt(proj1 Mx)En)as(-> & holder & dst & actual & Fields & Actual).
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z true YaC dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(apply in_or_app;right;now left)I Slot R Q Dst Key Val Eval Seed).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false(Build_record_table 8 20 24 32)dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(now left)ltac:(now left)Slot R Q Dst Key Val Eval Seed).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yaha start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false(Build_record_table 40 52 56 8)dst key(n2w 1)v owns Mx Rec Sub Pl Bo Link
ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val Eval Seed).
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YA;rewrite(Ynn key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:Yj call ev 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yj call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
exact(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z key(n2w 1)v Kx Mx Rec Sub Pl Bo Link FreeChild R Q Dst Key Val Eval Seed).
Qed.
End Storage.
End QbxH.

Module QbZz.
Import QbxH QaSL QIR QMY Qb9 Qalh Qaz6.
Import QavX QZB Qaiq Qair QaCO.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import QbuW.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.

Import QaV4 QcT QfT QwC Qah QbZy.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).

Theorem journal_loop_mark_site(x z:S)field body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yj head tab 72=Word(n2w 0) ->Yj head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached QG.entry_call start(YkU field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
QJ.entry_call x(strlit "htab_set")(Ynp field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->(live call /\Yc4 call tx) ->Yep tx log call ->YoW call tx fence ->
(match field with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key /\YZ call bs tx msg fence first Kx /\Yb5 20 Kx key
end) ->(live z /\Yc4 z tx) /\Yep tx log z /\YoW z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set") (Ynp field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(YA0 x field body ls rt(proj1 Mx)En)as(-> & holder & dst & actual & Fields & Actual).
assert(Apply:forall side row Kx,
List.In row(YBg side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj call(YLr side bs tx msg)(record_offset row)=Word dst ->
YZ call bs tx msg fence first Kx ->
(match side with Some block => (block=true ->row=YaC) /\Yb5(record_key_size row)Kx actual|None=>True end) ->
Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->
Yep tx log z /\YoW z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v
(YhY call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval
_ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only & Size & Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b & len & O & C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply(Some true)YaC Kx ltac:(apply in_or_app;right;now left)I Slot R
(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R
ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yaha start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns
ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YA;rewrite(Ynn key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:Yj call ev 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yj call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yj call msg 152=Word tab);unfold Yj.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.
End QbZz.

Module QbdO.
Import Q58.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QyG.
Import Qep Qdu Qca.
Import Qld Qei Qfo QdF QoX Qah Qce.
Import QOw QAU Qjq QRN Qbg Qbl.
Import QbV QOU Qbw ProtectedGlobal Qa2 Qak.
Import Qad QOE Qwe Qbs Qav QZ Qae QgW QVu QnG Qbc QC3 QaI QJ QaJ.
Import lemmas.
Import Q5R.
Import extra.
Import Qa0 Qff Qee Q3z QbY Qw3 Qrn QaL QazG Qar Qa4 Qbf Qcd QeE QbA.
Import QoF.
Import QIP Qac QbM.
Local Definition deposit_hash_statement:=
discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;strlit "journal_n"].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key(preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Theorem YbNm {F}(s t:state 64 F)hp n st pad frontier ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "code_len")n ->YbY s st pad frontier ->
evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(Yh guestFn_set_code)s YiA en /\
Ya en(strlit "h")hp /\Ya en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
Yo en(Yaa hp(n2w 32)) /\w2n hp+32<=w2n(Yaa hp(n2w 32))<=w2n Yy /\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;strlit "journal_n"] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(YiA,en)=(Some(panSem.Return ret),fin) /\Qac.Yl t=Qac.Yl fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdK en z(n2w 32)val(proj1 M)eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
change(Yo s p)in P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;destruct(Ydl q rest c last ret(YlT q eq_refl)Tail)as(u & Hash & Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:YbY c st pad frontier).
{ destruct Scratch as(St & Pd & Rest);unfold YbY;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
destruct(YcW c u None _ _ Hash)as(hbody & hls & hsh & hval & hfin & Hen & Hrun & Hframe & Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs & pc & ls & sh & v & mid & fin & _ & L & _ & Eq & Hit & Updates & ->).
pose proof(YN _ _(proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(YNZ(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm & _ & Bm & _).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(YbD k _(@Ybw F k 6)deposit_hash_statement(All k K)c u None(YN _ _(proj1 M)_ _ At)Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du & _ & Bu & _).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yo;rewrite Ge,(Keys _(or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+ intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+ split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St & Pad & Ast & Ap & Sp & Pf).
eapply(Yb15 c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YN _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yy);lia.
Qed.

Import Q5R.
Import extra.
Import Qa6G Qid.

Import QaKD QawJ Qbo QaFD Qac Qoj.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ykyb {F}(s t:state 64 F)hp hash ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "h")hash ->
evaluate(YWT,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached YWT s(Yh guestFn_modify_state_commit)en /\
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\
Ya en(strlit "a")hp /\table_heap_frame s en hp(Yaa hp(n2w 56)) /\
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yl t=Yl fin /\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold YWT in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydl q rest s _ _(YlT q eq_refl)Run)as(u & Copy & Tail);
pose proof(reached_child YWT s _ _ _ _(reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(Yagt s u(strlit "a")hp M H Al Fit Copy)as(Au & End & _ & Fm & HighCopy).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ylc(strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydl q rest u _ _(YlT q eq_refl)Tail)as(v & Put & Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybc u _ _ _ Au)).
destruct(ProofBatch0088.QaFD.Ybyy u v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
destruct(evaluate_invariants _ _ _ _ Put)as(D & _ & Bt & _).
assert(Updated:table_heap_frame s v hp(Yaa hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yo;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yq in Bound by(pose proof(w2n_lt Yy);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydl q rest v _ _(YlT q eq_refl)Next)as(z & Commit & Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(YcW v z None _ _ Commit)as(p & ls & sh & value & fin & Ent & Body & Last & Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args & Get & Look & Tick).
assert(Fs:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as <-|discriminate Get].
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(YoG _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _(conj Body(conj Last _))))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(Ylc(strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as <-;reflexivity.
- eapply(Ya0K s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(YbD key _(Ybw key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yaa hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbdO.

Module Qb5m.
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
Import QaB QY QT QU QNd QZ QaD Qc6O Qge QcER Qj8 Qay2 QaI QQ QJ Qac QK9 Qc6P Qie QN Qc0 Qad Qav Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Theorem Yb32 {F}(s t:state 64 F)hp tx log tab key val ret field:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
aligned 3 hp ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n hp ->List.In field[16;48;64] ->Yaj s tx field tab ->YyP s tx log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached(Yh guestFn_jset)s(Yh guestFn_htab_set)en /\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin /\clock t=clock fin /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\Ya en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\w2n n<YbC /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\YwP s en hp log /\ YyP en tx log.
Proof.
intros M H Fit Bound J Cap T K V Al0 Before TxFit Field Slot(Hist & num & Count & CapN & Targets)Run.
set(root:=Yh guestFn_jset);set(start:=s).
pose proof(reached_root root start)as At.
destruct(Ycqo root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z & last & next & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
change(FLOOKUP(globals s)journal_key=Some(ValWord n))in N.
change(FLOOKUP(globals s)journal_key=Some(ValWord num))in Count.
rewrite Count in N;injection N as EqN;subst num.
destruct(Ygez root start s t hp log n tab ret M H Fit ltac:(lia)J Cap Count T Al0 At Run)
as(top & other & _ & Reach & _ & _ & _ & _ & _ & Ph & Retained & Older & _).
pose proof(YdNY s z other(proj1 M)Site Reach)as <-.
unfold Yo in Ph;rewrite G,FLOOKUP_UPDATE in Ph;injection Ph as EqTop;subst top.
destruct(YeCZ root start s t hp log n tab ret
(fun tb _=>exists off,List.In off[16;48;64] /\Yaj s tx off tb)
M H Fit ltac:(lia)J Cap Count T(ex_intro _ field(conj Field Slot))Targets At Run)
as(_ & zz & _ & Reach2 & _ & _ & _ & _ & _ & _ & NewTargets).
pose proof(YdNY s z zz(proj1 M)Site Reach2)as <-.
pose proof Count as N.
destruct(YaB journal_increment(Seq YaWr(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in *.
assert(AtCall:reached root start YaWr u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaB YaWr _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached(Yh guestFn_jset)s(Yh guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|refine(conj D(conj B(conj Older _)))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
assert(Small:w2n n+1<dimword 64)by(change(YbC)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia).
split.
- exact(YdKi s z en tx log hp next n Hist Count H Older D B
ltac:(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity) (proj1 Size)Before TxFit Retained eq_refl Small).
- exists(n+n2w 1)%w;split.
+ change(FLOOKUP(globals z |+(journal_key,ValWord(n+n2w 1)%w))journal_key=Some(ValWord(n+n2w 1)%w));rewrite FLOOKUP_UPDATE;reflexivity.
+ rewrite Yq by lia;split;[lia|].
intros i Lt;destruct(NewTargets i Lt)as(tb & ky & val0 & Cell & K0 & V0 & off & I & Dom & Sl).
exists tb,ky,val0;refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split].
* assert(De:memaddrs en=memaddrs s)by exact D;rewrite De;exact Dom.
* change(Yj z tx off=Word tb).
assert(SmallOff:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
unfold Yj;rewrite Older;[exact Sl| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb5m.

Module QdJa.
Import QaG QaR Qcwq QcFv QTB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbT Qbb Qas Qem QY QT QU QLt QZ Qb5 QaNT QaD QrK Qj8 QbGj QQ Qa9 QD2 QcIB Qbn ProtectedGlobal QbW QK9 QaG QN Qaq Qar QaO Qad Qbm QaT Qcd QchS Qcb QcC QfS.
Import Qjc Qa4 QFW QEF QeE.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Section RuntimeMarks.
Context {F:Type}(bs tx log msg fence first:word 64).
Variable extra:word 64->N->Prop.
Lemma YkXH(s t:state 64 F) (in_block:bool)row tab key value ret:
YZ s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->extra log YH ->Yau s ->
(in_block=true ->row=YaC) ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,extra b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YyP s tx log ->YyP t tx log.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Log Links BlockOnly Member Slot M T K V Fit Query Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Unique:List.NoDup(map Yv(old++fresh))).
{ rewrite map_app in ND;now apply NoDup_app_remove_r in ND. }
assert(Group:YcS s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
pose proof Group as Full.
set(specs:=if in_block then block_rows++[YaC]else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\YaP s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yv item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as <-.
assert(Live:YaM s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya6 s hp hp item br Ready(proj1 Rb));
pose proof(proj2 Sb);change(Yj s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as <-.
assert(E:item=r)by(apply(Ya6 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(Yb2I s t hp extra pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,extra b len ->YA b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YaKP s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).

intros(Hist & num & Count & Room & Targets).
assert(Check:globals_check journal_key(routine_keeps_global journal_key 16) (Yh guestFn_htab_set)=true)
by(vm_compute;reflexivity).
assert(Ct:FLOOKUP(globals t)journal_key=Some(ValWord num)).
{ rewrite(globals_check_sound journal_key _(@Yvk F journal_key 16)_ Check s t _(proj1 M)Run);exact Count. }
assert(Cells:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off FitO;unfold Yj;apply(proj2 Tframe);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }

destruct(Range _ _ Log)as(_ & _ & LogEnd).
assert(Record:forall i off,w2n i<w2n num ->off+8<=32 ->
Yj t(YgA log i)off=Yj s(YgA log i)off).
{ intros i off Lt FitO.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold Yj;apply(W _ _ _ Log);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros hp0 c H0 C0 off I.
unfold Yo in H0,P;rewrite P in H0;injection H0 as <-.
rewrite Ct in C0;injection C0 as <-.
destruct(Hist hp num H Count off I)as(r & S & Tr & Away & Saved).
assert(Off:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
assert(KeyFrame:forall i o,w2n i<w2n num ->(o=0 \/o=8) ->
Yj t(YgA log i)o=Yj s(YgA log i)o).
{ intros i o Lt Case;apply Record;clear - Lt Case;lia. }
destruct(bool_decide(Yv item=Yv r))eqn:Match.
+ apply bool_decide_spec in Match.
assert(E:r=item)by(exact(Ya6 s hp hp r item(proj1 Tr)(proj1 Live)(eq_sym Match))).
subst r;exists(Ydt item a);split;[rewrite Cells by exact Off;exact S|].
split;[exact New|split].
* intros b len b' len' [-> ->]Seg;apply(proj2(proj1 Kept(Ydt item a)ltac:(apply in_elt))
_ _ _ _ Log Seg).
* refine(YJ7 s t log(w2n num)(w2n num)hp stop item(Ydt item a)
(N.le_refl _)eq_refl KeyFrame _ Saved).
intros ky Region;destruct Origin as[Same|Fresh].
-- rewrite Same;exact(Y5L hp item ky stop Region(proj1 Span)).
-- exact(Ygfv t hp item ky stop a Fresh Region New(proj1 Span)).
+ assert(Ne:Yv item<>Yv r)by(intro E;assert(Bb:bool_decide(Yv item=Yv r)=true)by(now apply bool_decide_spec);congruence).
exists r;split;[rewrite Cells by exact Off;exact S|].
split;[|exact(conj Away(YJ7 s t log(w2n num)(w2n num)hp stop r r
(N.le_refl _)eq_refl KeyFrame(fun k R=>Y5L hp r k stop R(proj1 Span))Saved))].
apply(YpT t hp stop r(proj1 Span));apply(Yed s t hp r Tr Dom Byte).
intros b len x Seg InX.
assert(Ij:List.In off[16;32;48;64;24;56])by(clear - I;destruct I as[<-|[<-|[<-|[]]]];cbn[List.In];tauto).
destruct(journal_row off Ij)as(spec & Mem & Eq).
destruct(Ybg s tx _ fresh spec Tx Mem)as(xs & q & ys & E & ((_ & Gq) & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite E;apply in_elt).
change(Yj s tx(record_offset spec)=Word(Yv q))in Gq;rewrite Eq in Gq.
assert(EqR:r=q)by(apply(Ya6 s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));congruence).
subst q;rewrite ListEq in InQ;apply in_app_iff in InQ.
apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact InX].
apply in_or_app;destruct InQ as[L|[E1|R]];[auto|subst r;congruence|auto].
- exists num;refine(conj Ct(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tb & ky & val & Cell & K0 & V0 & off & I & D & Sl).
exists tb,ky,val;rewrite !Record by(clear - Lt;lia).
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Cells;[exact Sl|clear - I;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End RuntimeMarks.
End QdJa.

Module Qa96.
Import QdJa Qdp QaT.
Import Qbf.
Import QT.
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
Import QbX QY QNj QLt QZ QaD QrK Qj8 QK9 QNM QN Qaq Qar QaO Qad QaT QcC.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.


Import QIR Qbo QaR Qub QOx.

Import QaIJ QaNl Qa9 QaI Qbm QMY Q1o QrE.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qaz6 QbUn Ql2 Qbge QQ Qaf Qaa QU QaL QbI.

Import QaNm QbUo Qa9y QbT Qmy Qayq QdL QaOL QakC Qa4 QON Qbb.

Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:
YZ s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns log YH ->
List.In row tx_rows ->record_offset row<>32 ->
Yj s tx(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
Yb5(record_key_size row)owns key ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yep tx log s ->YoW s tx fence ->
Yep tx log t /\YoW t tx fence.
Proof.
intros Group Bs Tx Log Member Diff Slot M T K V Q Run(Links & J)St.
split.
- split.
+ exact(YaCZ s t bs tx msg fence first owns false row dst key value ret
Group Bs Tx Links ltac:(discriminate)Member Slot M T K V(or_intror Q)Run).
+ exact(YkXH bs tx log msg fence first owns s t false row dst key value ret
Group Bs Tx Log Links ltac:(discriminate)Member Slot M T K V(proj1 Q) (proj2 Q)Run J).
- refine(Ygnc s t bs tx msg fence first owns(Some false)row dst key value ret
Group Member Diff Slot M T K V Run St _).
pose proof(proj1(YawM s t bs tx msg fence first owns(Some false)row dst key value ret
Group Member Slot M T K V Run))as Keep.
pose proof Group as(hp & _ & _ & _ & _ & _ & _ & _ & Bound & _).
unfold Yj;apply(Keep tx 72 _ Tx).
unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qa96.

Module QaRn.
Import Q81.
Import Qb5m Qa96 QIR QMY Q1o QauU Qbm QaI QrE QaR QK9.
Import HostMemory.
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
Import QaA QgD QaCk QbM Qas QY QT QU QdI QbC QZ QaD QQ Qab Qdp QJ Qac QbW Qub QaNm QcU QabZ Qic QaLh Qie Qaq QaO Qad QaT QcC.
Open Scope N_scope.

Import alignment.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:
mapped s ->owns bs 80 ->owns tx 72 ->owns log YH ->Ybt s log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->
List.In(record_offset spec)[16;48;64] ->Yb5(record_key_size spec)owns key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->YZ s bs tx msg fence first owns ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Yep tx log s ->YoW s tx fence ->
Yep tx log t /\YoW t tx fence.
Proof.
intros Ms OwnB OwnT Jown(J & Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links & J0)St.
pose proof R as(h & os & fs & ws0 & Ptr & Ah & Max & BL & TL & MF & Ff & Fh & Bs & Ts & _ & Tr & _ & _ & _ & Bounds).
destruct(Ybg s tx _ _ spec Tr Member)as(xs & q & ys & _ & (Dd & _) & _).
destruct(Yb32 s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)
J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write & Je).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YU5 s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown
(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yau en).
{ refine(YMx s en bs tx msg fence first h top owns log YH 0 R Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Se:YoW en tx fence).
{ refine(Ybmj s en tx fence St _ Dom _).
- destruct St as((addr & _ & (_ & Field0) & _ & Low & High) & _).
intros tab Sl;rewrite Field0 in Sl;injection Sl as <-.
split;[rewrite <-Field0|split];unfold Yj;apply Write;
rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je)Se)
as((Lf & Jf) & Sf).
split;[exact(conj(Yb8 fin t End Lf)(YA1 fin t tx log End Jf))|].
change(YoW(Yl t)tx fence);rewrite End.
exact Sf.
Qed.
End QaRn.

Module Qbkb.
Import QbM.
Import QatG Qawt QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.

Theorem reserved_sponge_frame(start head entry t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp top:
mapped entry ->Yo entry hp ->Yo t top ->aligned 3 top ->
w2n hp<=w2n top ->w2n top<=w2n Yy ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals entry)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws") ->
memaddrs t=memaddrs entry ->be t=be entry ->
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a) ->
(forall a,w2n Yy<=w2n a ->memory t a=memory entry a) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
live entry ->live t /\(Yc4 entry tx ->Yc4 t tx).
Proof.

intros Me H Ht At Sp1 Sp2 Names World Dm Bm Low High Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live Old.
pose proof Old as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
pose proof Tb as(hq & a0 & b0 & Hq & Al & Cap & Grp).
pose proof(Yl8 entry hq hp Hq H)as ->.
pose proof(YvM entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yl8 entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
destruct(YaiI entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWc entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(Yd7 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split.
2:{ intros R;exact(YapE entry t bs tx msg fence first owns hp top RT Pre R H Ht Sp1 ltac:(lia)Dm Bm(fun a Bound Hi=>Band a ltac:(lia)Hi)). }
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvn entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|lia]. }
destruct(Y4X child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+ destruct(YU4 entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yaox t tx hp top Rows Sp1))))|].
split.
* unfold Yj in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End Qbkb.

Module QbAL.
Import Qazu Q0t QSR QbdO Qaz Qf8 Qalz Qj8 QaRn QaT.
Import QU.
Import QbM.
Import QatG Qawt QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.


Import Qbkb Q58 QIP QaIR Qdp QbT Qmd Qah Qax Qiu Q2p QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")Ynx root=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reserved_code_hash(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in
live owns s ->exists en fin,reached root s YiA en /\
Ya en(strlit "h")hp /\Ya en(strlit "code_len")clen /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(YiA,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\
live larger en /\Yb5 32 larger hp /\(Yc4 s tx ->Yc4 en tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_ & (Sc & _) & (hq & a0 & b0 & Hq & Al & Cap & _) & _) & _).
pose proof(Yl8 _ hq hp Hq H)as ->.
destruct(YbNm s t hp clen _ _ _ ret Ms H Cap Clen(Yabk start s M Base Root)Run)
as(en & fin & Visit & Hh & Hc & Loc & Top & Span & AllNames & Dm & Bm & Keep & Eu & Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(Ymq hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)
Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))
ltac:(intros a Up;apply Keep;[change(w2n YF)with 2701132496;change(w2n Yy)with 2952790016 in Up;lia|right;lia])
Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid & Rows).
assert(Group:YZ en bs tx msg fence first larger).
{ refine(Ya83 s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span)
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YE bs) (w2n pl)
ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in *;lia).
split;[exact Fit|].
intros x(j & Jj & ->);exists hp,32;split;[right;auto|unfold YA].
rewrite(Ynn hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End QbAL.

Module QbuX.
Import QbdO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ Qaf Qaa QQ QZ Qap Qld QaFD QIP Qcw Qoj QbN QU Qav Qwe Qei.
Import asm.
Import Q7W.
Import extra.
Import Q4O Q5R QaLO Qbo Qac QY Qoj QU Qab Qae Qad QZ QaKD.
Import Parameters.
Import QaPd.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import Qmd Qah Qax.
 
Local Example updates_ws:keeps_key(strlit "ws")Ynx YbEj=true.
Proof. vm_compute;reflexivity. Qed.
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=YiA.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yl y=Yl x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp /\alignment.aligned 3 hp /\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yh guestFn_jset)x ->
Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->
Yj x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem YbNk t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If Y2U YG0 panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]YbEj).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(Ydl g q s t ret Exit Run)as(u & Test & Rest).
pose proof(reached_root YiA s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(YpI _ _ _ _ Test)as[(flag & V & NZ & Install)| ->];[|exact Ps].
assert(Site:reached root s YG0 s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y2U YG0 panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp & H & Al & Max).
destruct(Ybv0 s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back & Hi).
assert(HS:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YP _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(Yn _ _ _ _ _ _ Site Visit)T K Val Slot
(Transfer s x _ _ M Fm ltac:(apply G;discriminate)ltac:(intros k[<-|[<-|[<-|[]]]];apply G;discriminate)(fun a0 A0=>Hi a0 ltac:(lia))Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)
by(intros key K;unfold Ya;rewrite(Ylc(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ylc(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args & p & ls & sh & val & z & last & A & Look & Site & Ev & Body & E & ->).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as <-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)
by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp & Ptr & Al & Max).
destruct(Ykyb c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back & Hi).
eapply(Same fin);[exact(YP _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (Yn _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1(path_mapped _ _ _ _ M Body))updates_ws Visit))Keys Hi Pc)Exec).
Qed.
End UpdatesHigh.
End QbuX.

Module Qb5n.
Import Qazu Q0t QSR QbdO Qaz Qf8 Qalz Qj8 QaRn QaT.
Import QU.
Import QbM.
Import QatG Qawt QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.


Import Qbkb Q58 QIP QaIR Qdp QbT Qmd Qah Qax Qiu Q2p QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import QbAL QbuX Qh5 Qbo.
Theorem reserved_set_code(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in

Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->
let Q:=fun x=>live larger x /\Yc4 x tx in
(forall en x y v dst desc,reached root s YiA en ->reached YiA en(Yh guestFn_jset)x ->
Yb5 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->
Yj x tx 48=Word dst ->Q x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
(forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->
Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->Yc4 s tx ->(live owns t /\Yc4 t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)
as(en & fin & Visit & Hh & Hc & Loc & Eu & Back & Jen & Words & Rows & TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback bs tx log fence).
set(Q:=fun y=>Q0 y /\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yl y=Yl x ->Q x ->Q y).
{ intros x y My E((Jx & Rx) & TrackX).
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(Yc4(Yl y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex
(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gts & _);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in *;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in *;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y /\(Track x ->Track y)) ->Q y)
by(intros x y(_ & Tx) (Ly & Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(YbNk en Q tx ptr clen hp Men Same _ _
(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E))
(fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(Yn _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_ & _ & (h0 & a0 & b0 & H0 & Al0 & Cap0 & _) & _) & _) & _) & _);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx & Rx) & J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm)
(proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy & Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger
(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm))
(table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm)
(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L
(Nm _(or_intror(or_intror(or_introl eq_refl))))Fee St). }
destruct(Same fin t(YP _ _ _ _ Run Ms)Back End)as((Lt & Rt) & Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(Yd4 t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End Qb5n.

Module QdJb.
Import QZB QaCO QabZ QaLy Q7X QamX.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import QAw QcMX QCc Qes Qfn Qap.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables(ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\YbA u msg).


Theorem loop_journal_data(s t:S)hp top cnt:
mapped s ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
globals t=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord cnt) ->
memaddrs t=memaddrs s ->be t=be s ->YPn s t hp top log ->
YG ev ->owns log YH ->YbH bs tx log bo arr floor ->
P s ->Scan t ->P t /\(Yc4 s tx ->Yc4 t tx).
Proof.
intros M Ptr Al Span Gl Dom Byte Write Fr Owned(BL & LB & BA & AT & AF)
((Sc & _) & Cache & (Storage & cap & Hcap & Account) & Link & (src & From & Src) & dst & To & Dst)St.
pose proof(proj1 Sc)as Tables.
pose proof Tables as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Fp & _).
pose proof(eq_trans(eq_sym H0)Ptr)as Eq0;injection Eq0 as ->.
pose proof(eq_trans(eq_sym Hcap)Ptr)as Ec;injection Ec as ->.
assert(After:Yo t top)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Old:YwP s t hp log)by(intros a Ha;exact(Write a(or_introl Ha))).
split.
2:{ intros R;refine(Ya03 s t bs tx msg fence first owns log YH hp top Tables Owned ltac:(lia)ltac:(lia)R Ptr After(proj1 Span)Dom Byte _).
intros a Ha Hole;apply Old;lia. }
split;[exact St|split].
2:{ destruct(YdBY s t bs tx msg fence first owns hp log hp Tables Ptr Owned ltac:(lia) (N.le_refl _)Storage Account Ts Dom Byte Old)as(Empty & Ready).
split;[exact(conj Empty(ex_intro _ top(conj After(Yaox t tx hp top Ready(proj1 Span)))))|].
split.
- unfold Yj;rewrite Write;[exact Link| |];destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;
change(w2n hp<=w2n top<=scratchStart)in Span;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Same:forall j,j<=168 ->Yj t msg j=Yj s msg j).
{ intros j Hj;unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));split;[exists src|exists dst];auto. }
destruct Cache as((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Yma w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:YZ s bs tx msg fence first R).
{ exact(YhY s bs tx msg fence first owns _ Tables
(YhY s bs tx msg fence first X other Group Extra)). }
pose proof Live0 as(h & H & A & Max & Base & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Size & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a /\exists b len,R b len /\YA b len a /\
~(w2n log<=w2n a<w2n log+YH)).

pose proof(eq_trans(eq_sym H)Ptr)as Eh;injection Eh as ->.
assert(New:YZ t bs tx msg fence first R).
{ refine(YU5 s t bs tx msg fence first hp top R log Full Ptr After Al Span BL ltac:(lia)(or_introl Owned)_ Ts Dom Byte Old).
rewrite Gl,!FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall a,watch a ->memory t a=memory s a).
{ intros a(_ & b & len & O & (Low & High) & Away);apply Old;[|exact Away].
destruct Full as(h1 & _ & _ & _ & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H1)Ptr)as Eq1;injection Eq1 as ->.
destruct(Bounds b len O);lia. }
pose proof(proj1 Span)as Grow;pose proof(proj2 Span)as Limit.
assert(Stable:Yb7 t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrp s t w bs lo hi(Yv item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply Ykg|].
unfold YA;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
assert(Cache:YaA t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(Yh4 s t hp top w item Ready Grow
ltac:(rewrite Gl,!FLOOKUP_UPDATE;reflexivity)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low & _);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(Ytb s hp item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YA in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split.
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(Yd4 t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(Yd4 t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.
End QdJb.

Module QbHT.
Import QZB QcvT.
Import Qzv.
Import QcvS QWm.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).

Definition commit_layout(s:S):=Lay s /\Scan s owns /\Yh0 s written second /\
forall a,(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a ->
memory s a=memory head a.

Theorem YeHv(s t:S)row dst key value ret:
mapped s ->YG ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
List.In row tx_rows ->~List.In(record_offset row)[8;24;40;56] ->record_offset row<=64 ->
YaLk s row dst ->Yj s tx(record_offset row)=Word dst ->
Yb5(record_key_size row)owns key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
commit_layout s ->commit_layout t /\
((record_offset row=16 \/record_offset row=48) ->Yc4 s tx ->Yc4 t tx).
Proof.
intros M Fr Sub Pl Bo Link Member Off Size Linked Slot(Fit & Cover)T K V Run(L & (Sc & Ix) & Tb & Wt).
pose proof(YhY s bs tx msg fence first owns owns(proj1 Sc) (proj1 Sc))as Full.
destruct(Yd3a s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns owns row dst key value ret M L Ix Full Sub Member Off Size Linked Slot Fit Cover T K V Run)as(Lt & St & New & Stable & High & Warm0 & _ & Exp).
split.
2:{ intros Offs Rows.
refine(Yhk4 s t bs tx msg fence first owns row dst key value ret(proj1 Sc)Member Offs Slot M T K V Run Rows _ Exp).
intros i OffI;unfold Yj;apply(Stable tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto))).
destruct(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & Fp & _).
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Keep:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O;exact(Stable b len a(or_introl O))).
assert(Warm:forall h r,Yo s h ->Ybb s h r ->Yj s msg 152=Word(Yv r) ->
forall b len a,YV r b len ->YA b len a ->memory t a=memory s a)
by(intros h r H Rr;exact(Warm0 h r 152 H Rr(or_introl eq_refl))).
split;[exact Lt|split;[exact St|split;[exact(Ydcn t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YA;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Ykg|].
unfold YA;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
- destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
- apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
- apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply Mw;lia.
- inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_ & Sl) & _);change(Yj s msg 152=Word(Yv r))in Sl.
assert(E:tab=Yv r).
{ unfold Yj in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:YV r(Yv r)88)by(left;auto).
pose proof(YOw s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold YA;rewrite Yq by lia;lia.
- apply Mw;lia.
- apply Mw;lia.
Qed.
End Storage.
End QbHT.

Module QbK8.
Import QdL.
Import QbHT QbDH QbDG Qa0g Qix Qax7 Qge.
Import Qzv.
Import QaCk.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Theorem YeHC(s t:S) (next cnt:word 64):
mapped s ->YG ev ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->
owns log YH ->w2n bs+80<=w2n log ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord cnt) ->
memaddrs t=memaddrs s ->be t=be s ->aligned 3 next=true ->
(forall hp,Yo s hp ->w2n hp<=w2n next /\w2n next<=w2n Yy /\YPn s t hp next log) ->
L s ->L t.
Proof.
intros Ms Fr Pre Ord OwnLog JLo JB BA AT ArrF PB MT TW G Dm Bm Al Grow(Lay & (Sc & Ix) & Tb & Wt).
assert(JHi:w2n log+YH<=w2n tx)by lia.
pose proof Tb as(hp & a0 & b0 & H & Alh & Cap & Grp).
destruct(Grow hp H)as(Lo1 & Hi1 & Write).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yuz _ h1 hp H1 H)as E1;subst h1.
assert(Ht:Yo t next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n log \/w2n log+YH<=w2n a) ->memory t a=memory s a).
{ intros a Hi Hole;apply Write;[left;exact Hi|lia]. }
assert(Span:w2n hp<=w2n next<=w2n Yy)by lia.
destruct(YfrZ s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp next log YH
Lay Ix Ms H Ht Al Span
(fun old fresh warm _ _ _ G0 a C=>YeHj s bs tx msg fence first hp log YH owns old fresh warm RT OwnLog JLo JHi H G0 a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm Band)as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).

split;[exact Lt|split;[exact(conj(Yd7 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns _ RCt)Ixt)|split]].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n log+YH<=w2n a)by(intros ax Wax;lia).
exact(Yvn s t written second hp next Tb H Ht Al Span Dm Bm(fun a Wa Ha=>Band a Ha(or_intror(Ab a Wa)))Ord).
- intros a Hit;rewrite<-(Wt a Hit).
pose proof(YvM s written second hp Tb H).
destruct(auth_band_cases start bs pl bo ev msg tab a Hit)as[W|(EndA & _)];[|apply Band;lia].
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Inside;apply Band;lia.
+ subst a;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n next<=scratchStart)in Hi1.
apply Write;[right|];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Storage.
End QbK8.

Module Qb5o.
Import QdJb QaWm QZB QcvT Qh5.
Import Qm9 Q3N.
Import QbK8 QdI Q83.
Import QdL.
Import QbHT QbDH QbDG Qa0g Qix Qax7 Qge.
Import Qzv.
Import QcvS QWm.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(Yh guestFn_jset).

Local Abbreviation row48:=(Build_record_table 48 32 32 8).
Local Abbreviation Qst:=(fun x=>live x /\Yc4 x tx).
Lemma code_48_set(s t:S)dst key val ret:
mapped s ->(forall b len,base b len ->owns b len) ->YG ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yb5 32 owns key ->Yj s tx 48=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Qst s ->Qst t.
Proof.
intros M Sub Fr PB BT Link Q Slot T K V Run((Ls & Data) & Rs).
pose proof Ls as(LayS & (Sc & Ix) & _).
assert(Tin:List.In row48 tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
assert(Off:~List.In(record_offset row48)[8;24;40;56])by(vm_compute;intuition discriminate).
pose proof(YfbP s tx row48 dst Rs(or_intror eq_refl)Slot)as Strong.
pose proof(YeHv start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex s t row48 dst key val ret M Fr Sub PB BT Link Tin Off ltac:(cbn;lia)Strong Slot Q T K V Run Ls)as(Lt & NextRows).
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->YZ s bs tx msg fence first R ->
YZ t bs tx msg fence first R).
{ intros R Inc RT.
pose proof(YhY s bs tx msg fence first owns R(proj1 Sc)RT)as Full.
assert(QR:Yb5 32 R key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & O & Fit);exists b,len;exact(conj(Inc _ _ O)Fit)]. }
destruct(Yd3a s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns R row48 dst key val ret
M LayS Ix Full Sub Tin Off ltac:(cbn;lia)Strong Slot(proj1 Q) (proj2 QR)T K V Run)as(_ & _ & New & _).
exact(Yd4 t bs tx msg fence first _ R(fun b len O=>or_intror O)New). }
split;[split;[exact Lt|]|exact(NextRows(or_intror eq_refl)Rs)].
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some false)row48 dst key val ret M Fr Sub Tin _ Slot T K V Run _ Data).
- split;discriminate.
- intros R Inc((RT & _) & _);destruct Lt as(_ & ((_ & Cat) & Sep) & _).
exact(conj(conj(Post R Inc RT)Cat)Sep).
Qed.

Theorem loop_code_publish(root:prog 64)(entry s t:S)dst key val rv:
mapped entry ->reached root entry jset s ->
(forall b len,base b len ->owns b len) ->YG ev ->
YbH bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written+88<=w2n second ->Yj head msg 152=Word tab ->
Ybt s log ->
Yb5 32 owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
Yj s tx 48=Word dst ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Qst s ->Qst t.
Proof.
intros M At Base Fr Geo PB MT TW Ord Link(J & Cap)Q Tab K0 Value Slot Run((Init & Data) & Rows).
pose proof Geo as(Before & JB & BA & AT & FloorLo).
pose proof Init as(_ & (R & _) & _).
pose proof(proj1 R)as(h & os & fs & ws0 & H & _ & Max & BL & TL & MF & Ff & Fh & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YCk root entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log YH)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Field:Yj en tx 48=Word dst).
{ unfold Yj;rewrite Write;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,Yo s q ->w2n q<=w2n top /\w2n top<=w2n Yy /\YPn s en q top log).
{ intros q Hq;rewrite(Yuz _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(YeHC start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply Ykg)ltac:(lia)Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
destruct(loop_journal_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s en h top _ Ms H Al Span Names Dom Byte Write Fr Jown Geo Data(proj1(proj2 Mid)))as(MidData & Rnext).
destruct(code_48_set en fin dst key val v Me Base Fr PB ltac:(lia)Link Q Field T K V Exec(conj(conj Mid MidData)(Rnext Rows)))as(Last & Rd).
split;[|change(Yc4(Yl t)tx);rewrite End;exact Rd].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second _ ev addresses Ex ltac:(apply Base;left;right;auto)Ord Fr fin t(YP _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End)Last).
Qed.
End Storage.
End Qb5o.

Module QbZA.
Import QaO.
Import Qazu Q0t QSR QbdO Qaz Qf8 Qalz Qj8 QaRn QaT.
Import Qagk Qa3 QaV QbC QfG.
Import Qb5n Qb5o QaGX QrW QaOI QaFH Qqw Qd7 QaW QdI QaA Qas Qh5 QJ.
Import QU.
Import QbM.
Import QatG Qawt QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.


Import Qbkb Q58 QIP QaIR Qdp QbT Qmd Qah Qax Qiu Q2p QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import QbAL QbuX Qh5 Qbo.

Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy call ->
reached Ycy call YiC hs ->Ya hs(strlit "authority")key ->Yb5 20 owns key ->
lreach YiC hs q u ->YJ q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->
let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yaf o ->lower<=clock t ->
YG child ->(forall a len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->
YbH bs tx log bo arr floor ->
w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yj head msg 152=Word tab ->
(forall x,reached Ycy call(Yh guestFn_jset)x ->Ybt x log) ->
let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) ->
(p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->
reached Ycy call p x ->Ya x(strlit "addr")key ->Yb5 20 R key ->
evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
live R x ->Yc4 x tx ->(live R y /\Yc4 y tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->Yc4 s tx ->(live owns t /\Yc4 t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(Yn _ _ _ _ _ _ Hs(Yac _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YaNu call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> & ptr & clen & Hcode & Hlen & _).
pose proof(Yaig hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcG u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_ & _ & (hp & a0 & b0 & H & _) & _) & _).
pose proof Geo as(BL & LB & BA & AT & AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret
M Base(Yn _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply Ykg)ltac:(apply Sub;left;left;apply active_key_region)
ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp /\len=32))
row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (Yn _ _ _ _ _ _ Visit Rj))
_ _ _(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))
BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex
YiA en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link
(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X & RX)EvalX.
pose proof(YaN _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp /\len=32))p x y v(fun _ _ O=>or_introl O)Kind
(Yn _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a & len & O & Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End QbZA.

Module QbZB.
Import QZB QaCO.
Import Qm9 Q3N.
Import QbK8 QdI Q83.
Import QdL.
Import QbHT QbDH QbDG Qa0g Qix Qax7 Qge.
Import Qzv.
Import QaCk.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(Yh guestFn_jset).
Lemma Ybpp s t:owns fence(w2n first-w2n fence) ->w2n written<=w2n second ->
mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->L s ->L t.
Proof.
intros owned Ord M E D B A.
- destruct A as(Layout & Gr & Pair & Words).
pose proof Pair as(h & a & b & Ptr & Al & Max & _).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:Yo t h)by(unfold Yo;rewrite Gl;exact Ptr).
split;[|split;[exact(Yyt s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+ refine(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s t h h Ex Layout(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+ exact(Yvn s t written second h h Pair Ptr Top Al ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
+ intros;rewrite Mem;auto.

Qed.

Theorem YbJL(entry s t:S)key rv:
mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->YG ev ->
YbH bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->Yj head msg 152=Word tab ->
Ybt s log ->
commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
L s ->L t /\(Yc4 s tx ->Yc4 t tx).
Proof.
intros M At Addr Q Base Fr(Before & JB & BA & AT & FloorLo)PB MT TW Ord Link(J & Cap) (Storage & hp & H & Account)Run Init.
pose proof Init as(_ & (R & _) & _).
assert(After:w2n log+YH<=w2n tx)by lia.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
destruct(YyG entry s tx(proj1 M)At Ts)as(dst & arg & val & _ & Slot & Tab & Key & Value).
pose proof(Yx3 entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YCk commit entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log YH)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
destruct(YdBY s en bs tx msg fence first owns h log h(proj1 R)H Jown After
(N.le_refl _)Storage Account(Nm _(or_intror(or_introl eq_refl)))Dom Byte(fun a Hi=>Write a(or_introl Hi)))as(Empty & Ready).
assert(TxWord:forall i,i<=64 ->Yj en tx i=Yj s tx i).
{ intros i Bound;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yj en tx 16=Word dst)by(now rewrite TxWord by lia).
assert(Strong:YaLk en YvT dst).
{ apply(YfJq en tx h dst Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as <-;lia. }
assert(Member:List.In YvT tx_rows)by(unfold YvT,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.

assert(Grow:forall q,Yo s q ->w2n q<=w2n top /\w2n top<=w2n Yy /\YPn s en q top log).
{ intros q Hq;rewrite(Yuz _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(YeHC start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply Ykg)Ord Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
pose proof(YeHv start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en fin YvT dst key val v Me Fr Base PB ltac:(lia)Link Member ltac:(vm_compute;intuition discriminate)ltac:(unfold YvT;cbn;lia)Strong Field Q T K V Exec Mid)as(Last & NextRows).
split.
2:{ intros Rs;change(Yc4(Yl t)tx);rewrite End.
apply(NextRows(or_introl eq_refl)).
refine(Ya03 s en bs tx msg fence first owns log YH h top(proj1 R)Jown After ltac:(lia)Rs H Top(proj1 Span)Dom Byte _).
intros a Hi Hole;apply Write;lia. }
exact(Ybpp fin t ltac:(apply Base;left;right;auto)Ord(YP _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End)Last).
Qed.
End Storage.
End QbZB.

Module Qb5p.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import QAw QcMX QCc Qes Qfn Qap.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables(ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\YbA u msg).

Theorem loop_commit_data input ctxt s0 k lower(s t:S)key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start commit s ->lower<=clock t ->
Ybt s log ->
mapped s ->Ya s(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->YG ev ->
YbH bs tx log bo arr floor ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
P s ->Scan t ->P t.
Proof.
intros D Init U Pair Root Time Names M Addr Q Sub Room Fr Bounds Run
((Sc & Ix) & Cache & Rows & Link & (src & From & Src) & dst & To & Dst)End.
assert(Reg:Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
destruct(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower commit s t key ret D Init U Pair Root Time(or_introl(conj eq_refl Names))
M Addr Q Owned Room Bounds Rows Run(conj Reg Cache))as(Next & _ & CT).
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _).
pose proof(w2n_lt h)as HL.
destruct Bounds as(BL & LB & BA & AT & AF).
destruct Names as(J & Cap).
set(watch:=fun a:word 64=>a=(ev+n2w 112)%w \/a=(msg+n2w 16)%w \/a=(msg+n2w 32)%w).
assert(Cover:forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len /\YA b len a).
{ intros a[->|Cases].
- left;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|].
unfold YA;destruct Cases as[->| ->];rewrite Yq by lia;lia. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+YH)).
{ intros a Hit;destruct(Cover a Hit)as[H|_].
- change(2952790016<=w2n a)in H;change(w2n h<=2952790016)in Max;lia.
- destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n h<=2952790016)in Max.
destruct Hit as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yb8B s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Addr Q Sub Room Cover Away BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap Reg Rows Run)as(_ & _ & Keep).
split;[exact End|split;[exact CT|]].
split;[exact Next|split;[unfold Yj;rewrite Keep by(now left);exact Link|]].
split;[exists src|exists dst];split;try assumption;unfold Yj;rewrite Keep by(right;auto);assumption.
Qed.
End Transfer.
End Qb5p.

Module QbZC.
Import Qazu QaRn Qalz QCT QDp QaT.
Import QZB.
Import QbZB Qb5p QIr Q3N Qm9 QRV QW1 QAy QT9.
Import QbK8 QdI Q83.
Import QdL.
Import QbHT QbDH QbDG Qa0g Qix Qax7 Qge.
Import Qzv.
Import QaCk.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(Yh guestFn_jset).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start commit en ->lower<=clock t ->
Ybt en log ->
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->
w2n msg+176<=w2n packet ->YG ev ->
YbH bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->Yj head msg 152=Word tab ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
live en ->live t /\(Yc4 en tx ->Yc4 t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout & Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence /\L x /\(Yc4 en tx ->Yc4 x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St & hp & H & A) & Ls & Ready & TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0 & B0 & L0 & Fee & St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(Ybpp start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq & Hq & Rq).
exists hq;split;[unfold Yo;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0 & Sl & Ry).
exists r0;split;[unfold Yj;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YDb s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YVK s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(Y1w en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C & Lu & ReadyU & Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YQn u v value Mu(YabG u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm & _ & Bm & _);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(Ym2 en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:Ybt u log).
{ destruct Names as(J & Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(YbJL start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv & KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A & B & L0 & Fee & St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YyG en u tx(proj1 Map)Visit Ts)as(dst & arg & val & _ & Slot & Tab & Arg & Value).
pose proof(Yx3 en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns YvT dst key val value
Mu _ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL & LB & BA & AT & AF).
refine(proj1(YaxW en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_ & (Sc & _) & _).
destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }

pose proof(proj2(Final(YP _ _ _ _ Run Map)))as(Lt & Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret
D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.
End QbZC.

Module QbZD.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QZ QaM QanS QQ Qat Qab Qfb Qac Qaf QJ Qbs Qaa Qad Qbo Qam Qav QbU Qae.
Import QN.
Import QawJ.
Import Parameters.
Open Scope N_scope.


Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example Yan6:
nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.

Local Example nonce_callee_bindings:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:
Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YDM _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Below].
apply(YBi a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:
Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YDM _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Ne].
apply(YBi a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.

Import Qa2 QbL QaP.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)nonce_copy)
[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ykyy {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u v,Yl v=Yl u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->Yl en=Yl s ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,Yo pre hp /\aligned 3 hp /\w2n hp<=w2n Yy) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->
(forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite Yan6 in Run.
destruct(YPO _ _ _ _ _ nonce_body s s t ret ltac:(rewrite <-Yan6;apply reached_root)Run)
as(vs & body & ls & rt & value & loaded & finish & Args & Lookup & ReadAt & ReadRun & AtCopy & Tail & ->).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as <-.
destruct(QbL.YdY _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w & E & Name & _).
injection E as <-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl
(Read _ _ _ ReadAt eq_refl Arg(Same s(set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp & Heap & Align & Cap).
destruct(YaB nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(Yagt before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)
Heap Align Cap Copy)as(Ptr & Fit & _ & Frame & HighCopy).
destruct(YaB nonce_store nonce_finish copied finish ret eq_refl Suffix)
as(updated & Store & Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaB nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)
as(saved & CommitRun & End).
apply YoG in End;subst finish.
destruct(YcW updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)
as(pc & ls' & rt' & v & last & Entry & Body & Exit & Bind).
pose proof Entry as(vs' & Args' & Lookup' & Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yai updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->
Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybl _ nonce_store eq_refl _ _ _ Store Logic.I),
(Ybl(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybl _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names & Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_ & Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_ & Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & B & _).
assert(Updated:table_heap_frame before updated hp(Yaa hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold Yo;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(YbD key _(Ybw key 5)nonce_copy(Check key In)
before copied None(YN _ _(proj1 Map)_ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(Yl saved=Yl last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg
(Same updated(set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys High))Body).
Qed.

Theorem YbNo {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u v,Yl v=Yl u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,Yo pre hp /\aligned 3 hp /\w2n hp<=w2n Yy) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->
(forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
exact(Ykyy s t ret R Post Map Initial Same ReturnFrame
(fun en last v At _=>Read en last v At)Position Transfer Edit Run).
Qed.
End QbZD.

Module QbZE.
Import Qazu QSR Qalz Qj8.
Import QavX QZB Qaiq QOx.
Import Qbo QbZD.
Import QatG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qqv Q7V Qbe Qag Qac QMe Qao QaW Qa2 Qah ProtectedGlobal Qajc Qvc QaN Qd7 Qadw Qam.
Import Qcp Qbr QfT QwC.

Import QQP Qafw QAw Qavz QadI QatF QG Qap QY QZ Qbg Qc5 Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qaub Qzv Qagl Q3N QSP QKu.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\Yc4 u tx).


Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_nonce(s t:S)ret:
mapped s ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->
YG ev ->owns fence(w2n first-w2n fence) ->
evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->
P s ->
(forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->
forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->
evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last /\(Track en ->Track last)) ->P t /\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0 & Rows0);split;[|exact(YDq ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }

set(R:=fun u:S=>mapped u ->P u /\(Track s ->Track u)).
assert(Lift:forall u v,Yl v=Yl u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu & Ju);split.
2:{ intros First;destruct(Ju First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(YbNo s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YP _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_ & _ & (h & a0 & b0 & H & Al & Cap & _) & _) & _) & _).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0) & J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region
Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)
Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA y msg).
{ exact(YHT sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm0 & Mf & End & _).
pose proof(Yl8 sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YGS sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
* exact(Yvn sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
* pose proof(YvM sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+ split.
* refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
* refine(YwK sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo & Up & _);change(w2n ev+280<=2965299200)in Up.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End QbZE.

Module Qbma.
Import QaOL Qa95 QakC QdL Qaq QaT QbW.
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
Import QbX QY QNj QLt QZ QaD QrK Qj8 QK9 QNM QN Qaq Qar QaO Qad QaT QcC.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.


Import QIR Qbo QaR Qub QOx.

Import QaIJ QaNl Qa9 QaI Qbm QMY Q1o QrE.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_lookup(e site:S)bs tx log msg fence first hp top owns:
YZ e bs tx msg fence first owns ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->
Ya50 e site bs tx msg owns ->
w2n log+YH<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
Yep tx log e ->YoW e tx fence ->
Yep tx log site /\YoW site tx fence.
Proof.
intros Group H Last Grow Bs Ts D B Low Read Below Key(Links & OldJournal)St.
pose proof Group as(h & old & fresh & warm & Layout).
pose proof Layout as(Ptr & _ & _ & BT & TF & FM & MF & FH & B0 & T0 & Block & Tr & Warm & Gr & _).
pose proof(Yl8 e h hp Ptr H)as Eq;subst h.
pose proof(Read hp old fresh warm H Block Tr Warm Gr)as Rows.
split.
2:{ refine(Ybmj e site tx fence St _ D(eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold Yj;apply Low;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(Ya7e e site bs tx msg fence first hp top old fresh warm owns
Layout _ Last Grow(eq_trans Bs B0) (eq_trans Ts T0)D B Links).
intros a A;apply Rows.
destruct A as[X|[X|[X|(r & b & len & I & Seg & Cell)]]];[now left|now right;left|now right;right;left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|now split].
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj site(YgA log i)off=Yj e(YgA log i)off).
{ intros i off Lt Fit.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(YaCN e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(YAV e hp r b len T Seg)as(L & _ & Upper).
destruct(YUJ off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(Ybg e tx _ _ spec Tr Tin)as(xs & q & ys & Eq & (Dom & Field) & _).
assert(Slot:Yaj e tx(record_offset spec)(Yv r))by(split;[exact Dom|now rewrite Off]).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(Ya6 e hp hp q r Rq(proj1 T)).
rewrite(proj2 Slot)in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg In)).
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qbma.

Module QbZF.
Import Qbma Qazu Qa2 Qj8 QaD Qah.
Import QavX QZB Qaiq QOx.
Import QU.
Import Qbqc.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.


Import QrW QLQ.

Import SourceSemantics Parameters.
Import Qzv Q5V Qamv QalT Qes Qm9 Qfn Qiu QDi QbI QZ Qad Qae Qbg.

Import Qqw Qa3 QKu Q3N.

Import Qagl QAw QadI QatF Qap Qb1.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QatG Qagk QaFH Qazq QXd QdP.

Import Qbsm Qa95 QbeT Ql2 Qtl Qah Qig Qcr QaR Qes Qa9 Qh5.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns
q args body rt o initial key0(watch:word 64->Prop)child addresses:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygk head ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->
lreach Ygk head q u ->YJ q(strlit "htab_set")args ->
QJ.entry_call u(strlit "htab_set")args body ls rt ->
let entry:=set_locals ls(dec_clock u)in
evaluate(body,entry)=(o,t) ->Yaf o ->
Yo head initial ->w2n initial<=w2n Yy ->
Ya u(strlit "authority")key0 ->w2n fence<=w2n written ->
(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->
YG child ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0 /\len=24)in
live entry /\Yc4 entry tx ->cache_below entry written ->
(live t /\Yc4 t tx) /\cache_below t written /\
(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Fields) & Rows0)Below.
pose proof(YbnD head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(Ybbz head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt & (Sct & Ixt) & Tbt & Kept & Read).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qcr.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(Yayr _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(Yoy _ t hp ret Me H Al Cap E)as(Gk & (stop & Ht & At & Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm & _ & Bm & _).
pose proof(YvM entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_ & _ & _ & _ & _ & _ & _ & Bs & Tx & _).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG
(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)
ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt & Ct & Pt).
split.
2:{ split;[exact Bt|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)
BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbD journal_key _(Ybw journal_key 10)(Yh guestFn_htab_set)
ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YbRR entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)
Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yj;apply Kept;right.
destruct Fr as(Lo & Hi & _);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbZF.

Module QbK9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QY4 QcU QaR QTq QapZ QON Qdp QaA QbC Qas Qab QQ QfT QcT QtD Qa9 QaO Qbb QaT QJ Qaf Qaa Qao QZ QU QN QT Qad Qaq QaI Qag Qd7 Qam QtS Qc5.
Import Qama QwC Qh3 Qch Qax Qt4.
Import QafO QaGg Q7V.
Import Qd1.
Import QhN.
Open Scope N_scope.

Import QaDV Qarn Qjb QlG Qcr Qazu Qazq QfU.
Local Opaque evaluate Yi guestAst.
Local Definition YfBV:=match Yh guestFn_validate_authorization_checks with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Definition code_family:=Eval vm_compute in grow_preparation 14[strlit "get_code";strlit "is_valid_delegation"].
Local Definition code_member f:=existsb(fun k=>bool_decide(k=f))code_family.
Local Example tail_only_code:
forallb(YaE Ydv2 code_member)(functions guestAst)=true /\
excludes_site Ydv2 code_member YfBV=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma YaVJ {F} root(s u:state 64 F)field key:
YbYO root ->code s=Yi ->Ya s(strlit "addr")key ->
reached root s(YkU field)u ->Ya u(strlit "addr")key.
Proof.
intros Source C Addr Visit.
pose proof(YaT _ _(proj1 deploy_reads_only)root s _ _ C
ltac:(destruct Source as[->|[->|[->| ->]]];first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
refine(YbwV root s key C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact deploy_read_path|vm_compute;reflexivity])Addr _ u Visit _).
destruct field;first[reflexivity|discriminate Allowed].
Qed.

Local Lemma reached_first_step {F} root(start:state 64 F)q u:reached root start q u ->
(q=root /\u=start) \/exists p1 s1,child_run root start p1 s1 /\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1 & s1 & S1 & R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|eapply reached_child;eassumption].
Qed.
Lemma YlHm {F}(s u:state 64 F)field key:
code s=Yi ->Ya s(strlit "authority")key ->field<>transaction_code ->
reached(Yh guestFn_validate_authorization_checks)s(YkU field)u ->
Ya u(strlit "addr")key.
Proof.
intros C Auth Ne Visit.
change(reached(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]YfBV)s(YkU field)u)in Visit.
destruct(reached_first_step _ _ _ _ Visit)as[[Bad _]|(p & x & Step & Rest)];[discriminate Bad|].
pose proof(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))as Cx.
inversion Step;subst;clear Step.
- assert(Lk:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
match goal with H:QJ.entry_call s _ _ _ _ _|-_=>
destruct(Ydi s _ _ _ _ _ _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C H Lk eq_refl eq_refl)
as(a & -> & V & K)end.
cbn[eval lookup_kvar]in V;unfold Ya in Auth;rewrite Auth in V;injection V as <-.
exact(YaVJ _ _ _ field key(or_intror(or_introl eq_refl))Cx K Rest).
- pose proof(YaT _ _(proj1 tail_only_code)_ _ _ _ Cx(proj2 tail_only_code)Rest)as E.
destruct field;first[discriminate E|contradiction].
Qed.

Definition Ya53 f:=if decide(f=strlit "validate_authorization_checks")then strlit "authority" else strlit "addr".

Theorem YbnG {F}(s u:state 64 F)f field:
YKo f=true ->List.In f loop_readers ->code s=Yi ->
reached(bodyof f)s(YkU field)u ->field<>transaction_code ->
f<>strlit "get_code" /\forall key,Ya s(Ya53 f)key ->Ya u(strlit "addr")key.
Proof.
intros W Read C Visit Ne.
unfold loop_readers in Read;cbn[map List.In]in Read.
destruct Read as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- discriminate W.
- split;[discriminate|intros key A;exact(YlHm s u field key C A Ne Visit)].
- split;[discriminate|intros key A;exact(YaVJ(Yh guestFn_account_exists)s u field key
(or_intror(or_intror(or_intror eq_refl)))C A Visit)].
- split;[discriminate|intros key A;exact(YaVJ(Yh guestFn_get_pre_state_account)s u field key
(or_intror(or_intror(or_introl eq_refl)))C A Visit)].
- pose proof(YaT _ _(proj1 code_set_sites_checked)_ _ _ _ C(proj2 code_set_sites_checked)Visit)as E.
destruct field;first[discriminate E|contradiction].
Qed.


Import Qb9.
End QbK9.

Module QbUp.
Import QLQ QOr Qa3 Qbg Qqw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QY4 QcU QaR QTq QapZ QON Qdp QaA QbC Qas Qab QQ QfT QcT QtD Qa9 QaO Qbb QaT QJ Qaf Qaa Qao QZ QU QN QT Qad Qaq QaI Qag Qd7 Qam QtS Qc5.
Import Qama QwC Qh3 Qch Qax Qt4.
Import QafO QaGg Q7V.
Import Qd1.
Import QhN.
Open Scope N_scope.

Import QaDV Qarn Qjb QlG Qcr Qazu Qazq QfU.
Local Opaque evaluate Yi guestAst.

Import QbK9 QlG QdP QN6 QaRf Qh5 Qbv.
Local Example loop_authority_arguments:
allcalls(strlit "account_exists")Ygk=[[Var Local(strlit "authority")]] /\
allcalls(strlit "get_pre_state_account")Ygk=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
End QbUp.

Module Qbso.
Import QavX QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.
Theorem cache_recovery_step input ctxt s0 k(head x t:S)site(child:word 64)args b ls rt o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->Yaf o ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child in
live entry /\Yc4 entry tx ->live t /\Yc4 t tx.
Proof.
intros D start G Here Enter entry Run Fin Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbQ _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(Ya75 input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YkB)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YOq _ _ _ _ Re)(Yad _ _ _ D)).
pose proof(YvM entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(Yv(auth_row written a0))with written in L;lia. }
destruct(YaJU entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(YZo o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(YaQV entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yl8 entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(YfrY entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWc entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(Yd7 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(YapE entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvn entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|exact DigA|lia]. }
destruct(Y4X child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia| |exact Hi].
intros d Hd;pose proof(Yl8 _ digits d Hp Hd)as ->;lia. }
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+ destruct(YU4 entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yaox t tx hp top Rows Sp1))))|].
split.
* unfold Yj in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End Qbso.

Module QbZG.
Import QavX QZB Qair.
Import QatG Qawt.
Import Qay9 QpP.
Import Qbso QaJV QadC QaiF QYx Qdp QaR.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.
Theorem cache_authority_seed input ctxt s0 k(head x t:S)site(child:word 64)args b ls rt rv
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),t) ->rv<>ValWord(n2w 0) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child in
live entry /\Yc4 entry tx ->exists key,Yo entry key /\rv=ValWord key /\reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child owns(fun p len=>p=key /\len=24)t /\
Yc4 t tx /\YZ t bs tx msg fence first(Ykn owns key) /\
Yb5 20(Ykn owns key)key.
Proof.
intros D start G Here Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Seed.
pose proof(cache_recovery_step input ctxt s0 k head x t site child args b ls rt _ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run I Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw Seed)as(Final & RowsT).
destruct Seed as[Seed Rows0].
pose proof Seed as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbQ _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & oldb & H & Al & Cap & Grp).
destruct(Ya75 input ctxt s0 k x t site args b ls rt _ hp D G Here Enter Run I H Cap)as(Low & High & World).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YkB)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YOq _ _ _ _ Re)(Yad _ _ _ D)).
pose proof(YvM entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(Yv(auth_row written a0))with written in L;lia. }
destruct(YaJU entry t hp(Some(panSem.Return rv))(proj1 Me)BaseE H SrcHp Al Cap Run(YZo(Some(panSem.Return rv))I))as(top & Ht & At & Sp1 & Sp2).
pose proof(YaQV entry t _(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yl8 entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }

destruct(YbRc entry t hp rv Me H Al Cap Run Nz)as(Erv & Hz & B1 & B2).
pose proof(Yl8 _ top(Yaa hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(Yd0z start entry t rv M(Yad _ _ _ D)Re Run Nz)as(gate & key2 & _ & Ek & _ & _ & _ & _ & _ & Words).
rewrite Erv in Ek;injection Ek as <-.
assert(Ex:Yebt written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp).
{ apply(Yebq written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp Lay).
intros h row Ph Ready _ b0 len Seg.
rewrite(Yl8 entry h hp Ph H)in Ready.
destruct(Yc1 entry hp row b0 len Ready Seg)as(_ & Le);unfold YS;right;exact Le. }
destruct(YaiI entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Ex Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWc entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt & _).
exists hp;split;[exact H|split;[exact Erv|split;[exact(conj(conj Lt(proj2(proj1 Final)))(proj2 Final))|split;[exact RowsT|split]]]].
- exact(Ye3Y entry t bs tx msg fence first hp _ owns RT Pre H Hz At B1 B2
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi)).
- split;[pose proof(w2n_lt top);lia|].
intros a A;exists hp,24;split;[right;auto|exact(Words a A)].
Qed.
End QbZG.

Module QbZH.
Import Qazu Qbsn QaSL Qalz Qf8 Qaz QaT QaO.
Import QavX QZB Qair.
Import Qay9 QpP.
Import QatG Qh5.
Import QbC QU Qao.
Import Qbso QaJV QadC QaiF QYx Qdp QaR.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.

Import QXd QbZG QOr QakV QaB QEc QlG QbuW QaA Qas QwC QcT QfT.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ymj x ->
QJ.entry_call x(strlit "recover_authority")[Ytu]b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child in

(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
w2n written+88<=w2n second ->Yj head msg 152=Word tab ->Yj head tab 72=Word(n2w 0) ->
Yj head child 168=Word tab ->
let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->
let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yaf o ->
live x /\Yc4 x tx ->exists key,rv=ValWord key /\
reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(Ykn owns key)written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child owns(fun p len=>p=key /\len=24)t /\Yc4 t tx /\Yb5 20(Ykn owns key)key /\
(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YJ Ymj(strlit "recover_authority")[Ytu])by(destruct selection_ast as(_ & _ & ->& _);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yx y=Yx s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z Ymj child[Ytu]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab
D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))
as(key & Ptr & Erv & Recovered & RowsZ & RT & Q).
set(watch:=(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key /\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YP _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YP _ _ _ _ Run Mx).
destruct(Ydi u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)
as(arg & -> & A & K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as <-.
destruct(YbaP call t o(proj1 Mc)Eval Fin)as(ret & ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaB _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid & SetRun & EndRun).
destruct(YTh warm_addresses call mid None(proj1 Mc)SetRun I)as(pb & ll & rr & v & fin & Callee & Body & ->).
destruct(YA0 call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
assert(SlotHead:Yj call child 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yj call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:YZ sub bs tx msg fence first(Ykn owns key)).
{ pose proof RT as(hz & _ & _ & _ & Hz & Az & Lz & _).
destruct(YyX z bs tx msg fence first hz _ RT Hz)as(os & fs & wm & _ & _ & _ & _ & Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=Ykn owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R
(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex
sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final & RowsF).
pose proof(YP _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm & _ & Bm & _).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex
(Inc _ _ Own)Order Fr fin t Mf(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YDq fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback bs tx log fence entry).
{ destruct Track as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z Ymj[Ytu]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns
D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group
(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs & Ss).
assert(MsgSlot:Yj sub msg 152=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v
Full ltac:(now left)I MsgSlot Mc Dst Key Val Body
ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I
ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)
ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)
Fs Ss)as(Ff & Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.
End QbZH.

Module QdJc.
Import Q0t QSR QIR QMY QaD Qj8 QfN.
Import QavX QZB Qaiq Qair QaCO.
Import Qawt.
Import Qay9 QpP.
Import QatG.
Import QN6 QWB.
Import Qa2 Qau Qaj Q8g.
Import Qft Qag Qmc Qdd.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaH5 QaW QA5 QbK Qau QafO QY4 QQ5 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import Qbn QBS Qaah Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Q7V QMe Qd1 Qbv.
Import QamX QW1 QRV Qar Qa4.
Local Opaque evaluate Yi guestAst.

Import Q8O QW1 Q83 QavA.

Import QAw QCc QaFX Qarb Qa2Z Qa6 QfU Qain QabH Qfc QdH Qap Qae Q7X QamX QdZ.
Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.

Import Qaub QV8 QFo QLQ Qzv QKu Qazu.
Local Example tail_names_checked:
List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after child ->
reached Yax after YaX depth ->Yx depth=Yx after ->
reached YaX depth after_block_read entry ->
evaluate(after_block_read,entry)=(r,t) ->YaU r ->lower<=clock t ->
owns(n2w 88)(w2n bs+80-88) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
live entry /\Yc4 entry tx ->(live t /\Yc4 t tx) /\
(owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yep tx log entry ->YoW entry tx fence ->
Yep tx log t /\YoW t tx fence).
Proof.
intros D start U Pa Origin Root(Fr & _ & rec0 & Cur & Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y4L entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(YvM entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yl8 entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & NibEarly).
assert(Order:Ya9 start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry w D Origin
(Yn _ _ _ _ _ _ At Rel)Order)as(nib & Bound & Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry pl D Origin
(Yn _ _ _ _ _ _ At Rel)Npl)as(nib1 & Name1 & GapPl).
rewrite Bound in Name1;injection Name1 as <-.
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & a & _ & _ & _ & _ & Value & Span & _).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y65 input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns
Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Ht & Atop & Sp2 & _).
destruct(Yhk after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next & Hn & Grow).
unfold Yo in Ht;rewrite Ht in Hn;injection Hn as <-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbD key _(Ybw key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yao _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YjH entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qah.entry_ok journal_key Yq1)(functions guestAst)=true /\
keeps_key journal_key Yq1 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)
ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx
(Yao _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);
apply Names;cbn;tauto. }
destruct(YFU _ depth(proj1 M)To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(Y5k depth entry _(YN _ _(proj1 M)_ _ To)Order0 Rel)as(fp & sp & Fp & Spp & Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(YadZ input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(YaiI entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht Atop(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWc entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(Yd7 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(YapE entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvn entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry a D Origin
(Yn _ _ _ _ _ _ At Rel)NibA)as(na & Na & GapA).
rewrite Bound in Na;injection Na as <-;apply Keep;lia. }
destruct(Y4X child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop
(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+ destruct(YU4 entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yaox t tx hp top Rows Sp1))))|].
split.
* unfold Yj in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(SameJ:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End QdJc.

Module QbZI.
Import QIR QMY QSR Qalz QaD Qj8 Qaz.
Import Q0t.
Import QavX QZB Qaiq Qair QaCO.
Import QbPq.
Import Qay9 QpP.
Import QatG.
Import Qah.
Import Qao.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaT Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qap Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import QaIZ Qaub Qazu QaEh Qzv QKu QOx Qix QSP QWB Q3N QrW QN6.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex u /\Yc4 u tx).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Theorem authorization_key_write(s t:S):
mapped s ->YG ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay & (Sc & Ix) & Tb & Wt) & Seed) & Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.

pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yl8 s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YE bs))by(apply YlI;lia).
assert(Hi:w2n(YE bs)+64<=w2n tx)by lia.
assert(Ht:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k _;rewrite Gl;reflexivity).
destruct(YbCu s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YE bs)
Lay Ix Me H Ht Al(conj(N.le_refl _)Cap)
(fun old fresh warm _ _ _ G a C=>YbJD s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt & Ixt).
split;[|exact(Ya03 s t bs tx msg fence first owns(YE bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(Yvn s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(YvM s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+ destruct Inside;lia.
+ subst a;right;destruct Fr as(Low & High & _);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall tab xs u p loc sh o t,reached body call(YkU tab)u ->
YJ(YkU tab) (strlit "htab_set")xs ->
QJ.entry_call u(strlit "htab_set")xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Theorem loop_key_sites lower(origin:S)body call:
mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YE bs)) ->
reached Ycy origin body call ->mapped call ->
YG ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
loop_set_sites lower body call ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab(Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & dst & ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key Ydm Ycy=true)
(Yn _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
destruct(YcG x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjn en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yo z h)by(unfold Yo;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BsKey KeyLog
_ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)
Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ykg.
- intros;apply W;lia.
Qed.
End Storage.
End QbZI.

Module QbZJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Q7n QuT Qns Qyc QpM QND Qao Qc5 Qce QbU QIZ QNo QsJ Qb1 Qbq Qau Qov Qm9 Qes Qfn QAE QaG QhX QcU Qic QaR QHV Qagy QhK QaA Qas QgA QfG Qaq Qfc QdE Qkj Qbo Qad QY QZ Qae QW8 QFx QhJ Qaq5 QeG Qcl QaM QdH Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qab QaQ Qft QU Qaj Qai Qbg Qbl Qcx ProtectedGlobal Qa2.
Import QyY Qaeq Qar6 QFs.
Import QDL.
Import Qard QarN QfT QwC Q9P QdZ Qan Qht Qcp QCM Qaz QQP QaE Qawr Qast QP6 QFo QiN Qam QfU Qqv Qy7 QHM QHN.
Import Qaeh QWB Qawc Qain QavR QavS QatY Qal7 QN5 Qbv QKV Qan1 QarO Qars QKA QsF Qama QbC.
Import Qap QLQ QDi Q3u QSP QrW QbI Qiu Qjn Qbr QcZ.
Import QN6 Qagl Qzv Q5V.
Import QAV Qbw Qah.
Import QKu.
Import Qawt QaJY.
Import QrE.
Import QZB Qaiq Qair QaHC QaM2 QaLY.
Open Scope N_scope.

 
Lemma YhFj frame msg tab pl bo a i:
YG frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->
YiS pl bo a \/Yit frame msg tab a ->
List.In i[64;72;184;192] ->a<>(frame+n2w i)%w.
Proof.
intros(Lo & Hi & Al)Pl Bo Msg Tab At I EQ;apply(f_equal w2n)in EQ.
change(w2n frame+280<=2965299200)in Hi.
assert(Small:i<=192 /\i<>168)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];split;lia).
rewrite(Yq frame i)in EQ by(change(dimword 64)with 18446744073709551616;lia).
destruct At as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
1:destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in EQ by(unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia.
1:destruct Inside;lia.
all:subst a;rewrite Yq in EQ by(unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem YbCt {F}{Ex:word 64->N->Prop}(x head t:state 64 F)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab:
let bytes:=w2n packet_end-w2n packet in
let layout:=fun s=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex in
let call:=set_locals ls(dec_clock x)in
let live:=fun u=> (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA u msg) /\
Yh0 u written second /\forall a,YiS pl bo a \/Yit frame msg tab a ->memory u a=memory head a in
mapped x ->YD x frame ->YG frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->Yps f=true ->QJ.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->layout call /\live call ->layout t /\live t.
Proof.
intros bytes layout call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(Layout & Gr & Pair & Words).
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _).
pose proof(YaUW x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yo t hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YgH body call a(proj1 M)(YSz x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- refine(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns call t hp hp _ Layout(proj2 Gr)M Ptr Top A(conj(N.le_refl _)Cap)_ D B Low).
intros k InK;exact(G k(or_intror InK)).
- exact(Yad5 call t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48
ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own Ptr Top A(conj(N.le_refl _)Cap)
(fun k InK=>G k(or_intror InK))D B(fun a Bound _=>Low a Bound)).
- split;[exact(Yvn call t written second hp hp Pair Ptr Top A(conj(N.le_refl _)Cap)D B(fun a _ H=>Low a H)Order)|].
intros a At;rewrite <- (Words a At);apply Word;intros i;exact(YhFj _ _ _ _ _ _ _ Fr Pl Bo Msg Tab At).
Qed.
End QbZJ.

Module QbZK.
Import Q0t QSR QIR QMY QaD Qj8 QfN.
Import QavX QZB Qaiq QOx.
Import QbZJ.
Import Qay9 QpP.
Import QatG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Q7n QuT Qns Qyc QpM QND Qao Qc5 Qce QbU QIZ QNo QsJ Qb1 Qbq Qau Qov Qm9 Qes Qfn QAE QaG QhX QcU Qic QaR QHV Qagy QhK QaA QbC Qas QgA QfG Qaq Qfc QdE Qkj Qbo Qad QY QZ Qae QW8 QFx QhJ Qjn Qaq5 QeG QaE Qcl QaM QdH Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qab QaQ Qft QU Qaj Qai Qbg Qbl Qcx ProtectedGlobal Qah Qa2.
Import QyY Qaeq Qar6 QFs.
Import QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qard QarN QfT QwC Q9P QdZ Qan Qht Qcp QCM Qaz QQP QaE Qawr Qast QP6 QFo QiN Qam QfU Qqv Qy7 QHM QHN.
Import Qaeh QWB Qawc Qain QavR QavS QatY Qal7 QN5 Qbv QKV Qan1 QarO Qars QKA QsF Qama QbC.
Import Qap QLQ QDi Q3u QSP QrW QbI Qiu Qjn Qbr QcZ.

Import QN6 Qagl Qzv Q5V.

Import QAV Qbw Qah.

Import Qaub QAw QatF QadI Qan3 Qbe Qik.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@Yps f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qik.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(YbP 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yps in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.



Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):
let call:=set_locals ls(dec_clock x)in
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit frame msg tab a)frame addresses Ex in
mapped x ->YD x frame ->YG frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->Yps f=true ->QJ.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->live call /\Yc4 call tx ->(live t /\Yc4 t tx) /\
(w2n log+YH<=w2n tx ->Yep tx log call ->YoW call tx fence ->
Yep tx log t /\YoW t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv & Gr & (Cold & Cache) & Fields) & Rows0).
destruct Inv as(Lay & Scan & Tabs & Watch).
assert(Old:forall a,YiS pl bo a \/Yit frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(YbCt x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab
M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.

pose proof Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _ & Tx & Fm & Mf & End & _).
pose proof(YaUW x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yo t hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YgH body call a(proj1 M)(YSz x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top
(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _ Fee0 St);now rewrite Globals. }
split;[|exact(YGS call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0 & S0 & T0 & K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA & _)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0 & _ & _ & _ & H0 & _ & _ & B0 & B1 & B2 & B3 & B4 & _).
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as <-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+ now rewrite Globals.
+ intros;now rewrite Globals.
+ intros;now apply Low.
- refine(YwK call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+ now rewrite Globals.
+ intros;now apply Low.
+ apply Word;exact(YZP frame Fr).
Qed.
End QbZK.

Module QaIa.
Import QaPx QaEm QN6 QLQ QDi Q3u QSP QrW QbI Qiu Qbr QcZ Qac.
Import QdZ Qan.
Import QaQN QgA QaR QaN Qai QhK QP6.
Import QKV QsF.
Import QWB Qkj Qaeh Qaa7 Qbg.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QaNE QwC.
Import QaIZ QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QaHG QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition cache_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycy call ->Yx call=Yx after ->
(exists depth,reached Yax after YaX depth /\Yx depth=Yx after /\reached YaX depth Ycy call) ->
YD call frame ->YzE after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env /\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YEZ head Yl3 written 20 24 second ->Yyf head second upper 20 24 ->Data frame head ->YSS call head written ->
reached Ycy call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaU r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last /\forall a,Yit frame msg tab a ->memory last a=memory head a.

Theorem dispatch_from_cache_loop(after:S)frame:
mapped start ->reached QG.entry_call start Yax after ->
YG frame ->Ysb after msg bs ->
YOT after msg stop ->Yc8 after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
cache_authorization_loop after frame ->
initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack Pl Bo Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active Live.
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(YaAE depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
pose proof(YbQ YaX depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y7g=Some(ValWord msg)).
{ apply(YeC call frame 112 msg Active(Yca call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:Ysb call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold Yj in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=Ydq raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(Yebr call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc(proj1 Live)Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Nonempty:~exists env,Yj after msg 8=Word env /\Yj after env 152=Word(n2w 0)).
{ unfold Yj in Non;rewrite(f_equal fst Eq:memory depth=memory after)in Non;exact Non. }
destruct(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Nonempty H Base Order St New DataHead Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(Final & Words).
split.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns last y Rec Region
(YP _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
- intros other _ Ot _ _ a Hit.
pose proof(proj1 Ot)as T;rewrite Handle in T;injection T as <-.
destruct Fg as(_ & _ & _ & _ & Before).
destruct(proj1(proj1(proj1 Live)))as(hp & os & fs & wm & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds _ _ Pack)as Bound.
rewrite(f_equal(@memory _ _)End:memory y=memory last),(Words a Hit).
apply Before;exact(Y4X frame msg tab written pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_intror Hit)).
Qed.
End Tail.
End QaIa.

Module QbP1.
Import Qch.
Import QbC QU Qao.
Import Qbso QaJV QadC QaiF QYx Qdp QaR.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.

Import QXd QbZG QOr QakV QaB QEc QlG QbuW QaA Qas QwC QcT QfT.

Import QbDF Qaxu Qa3 QaU QgM Qay6.
Local Definition Yehe(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "validate_authorization_checks")
|panLang.Call _ f _=>bool_decide(f=strlit "validate_authorization_checks")
|_=>false end.
Local Example check_parent:collect_sites(Yi6 Yehe)Ymj=[Seq YPL Y46].
Proof. vm_compute;reflexivity. Qed.

Theorem YlG5 {F}(sc u:state 64 F)q args:
lreach Ymj sc q u ->YJ q(strlit "validate_authorization_checks")args ->
args=[Ytu;Var Local(strlit "rec")] /\
exists p ls rt rv z b loc sh v t,
QJ.entry_call sc(strlit "recover_authority")[Ytu]p ls rt /\
evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) /\rv<>ValWord(n2w 0) /\
let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
lreach Ymj sc YPL w /\
QJ.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh /\
evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) /\u=set_locals(locals w)t.
Proof.
intros Path Here.
assert(Mark:Yehe q=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(ProofBatch0087.Qaxu.YdXw Yehe Ymj sc q u _ eq_refl check_parent Path Mark)as(w & Prefix & Edge).
inversion Edge;subst;clear Edge;[discriminate Mark|].
destruct Here as[_ <-];split;[reflexivity|].
assert(At:lreach Ymj sc YPL w)by(eapply lrs;[exact Prefix|apply l_seql]).
destruct(Yfz6 sc w YPL[Var Local(strlit "rec")]At(conj eq_refl eq_refl))
as(ls & p & rt & rv & z & E & Run & W & _ & Nz).
match goal with H:evaluate(YPL,_)=(None,_)|-_=>
destruct(call_none _ _ _ _ H)as(b & loc & sh & v & t & En & Eval & EndRun)end.
subst w.
exists p,ls,rt,rv,z,b,loc,sh,v,t;exact(conj E(conj Run(conj Nz(conj At(conj En(conj Eval EndRun)))))).
Qed.
End QbP1.

Module QbUq.
Import panProps.
Import Qbe Qcv.
Import QLQ QOr Qa3 Qbg Qqw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QY4 QcU QaR QTq QapZ QON Qdp QaA QbC Qas Qab QQ QfT QcT QtD Qa9 QaO Qbb QaT QJ Qaf Qaa Qao QZ QU QN QT Qad Qaq QaI Qag Qd7 Qam QtS Qc5.
Import Qama QwC Qh3 Qch Qax Qt4.
Import QafO QaGg Q7V.
Import Qd1.
Import QhN.
Open Scope N_scope.

Import QaDV Qarn Qjb QlG Qcr Qazu Qazq QfU.
Local Opaque evaluate Yi guestAst.

Import QbK9 QlG QdP QN6 QaRf Qh5 Qbv.
Local Example loop_authority_arguments:
allcalls(strlit "account_exists")Ygk=[[Var Local(strlit "authority")]] /\
allcalls(strlit "get_pre_state_account")Ygk=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.

Lemma Ybof {F}(head u:state 64 F)q f xs b ls rt key:
(f=strlit "account_exists" \/f=strlit "get_pre_state_account") ->
mapped u ->lreach Ygk head q u ->YJ q f xs ->
QJ.entry_call u f xs b ls rt ->Ya u(strlit "authority")key ->
Ya(set_locals ls(dec_clock u))(Ya53 f)key.
Proof.
intros Which Mu Path Here Enter Auth.
pose proof(Yfo f _ _ _ _ xs Path Here)as InA.
destruct loop_authority_arguments as(A1 & A2);destruct getter_lookups as(L1 & L2).
unfold Ya in Auth.
destruct Which as[->| ->].
+ rewrite A1 in InA;destruct InA as[<-|[]].
destruct(Ydi u(strlit "account_exists")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L1 eq_refl eq_refl)as(w & _ & V & K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as <-;exact K.
+ rewrite A2 in InA;destruct InA as[<-|[]].
destruct(Ydi u(strlit "get_pre_state_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L2 eq_refl eq_refl)as(w & _ & V & K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as <-;exact K.
Qed.

Import QbPn QbDF Qb3b QXd QbP1 QadC Qag Qazq Qbr QaV Qagk QaW Qqw QaC QlG.
Theorem YboM {F}(head s t:state 64 F)o lower(P:state 64 F->Prop):
mapped s ->lreach Ygk head Ymj s ->
evaluate(Ymj,s)=(o,t) ->YaU o ->lower<=clock t ->
(forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q f xs u b ls rt o t,(f=strlit "recover_authority" \/f=strlit "validate_authorization_checks") ->lreach Ygk head q u ->lreach Ymj s q u ->
YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->P call ->P t) ->
(forall ls1 body1 rt1 rv z b ls rt o' t',
QJ.entry_call s(strlit "recover_authority")[Ytu]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals s)z)in
(exists q,lreach Ymj s q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yaf o' ->P s ->P(set_locals ls(dec_clock u)) ->P t') ->
P s ->P t.
Proof.
intros M Lc Run Flow Time Same Writer WarmStep Ps.
refine(YEG Ymj s P Yk6 Ycau M Same _ _ capture_selector_quote o t Ps Run Flow).
- intros q Pure x o0 z Path Live E Good;pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z Mx(Ydf no_reads YgZ q Pure x z o0(proj1 Mx)E)D B Live).
- intros q f xs Write Here x body ls rt o0 z Path Live En E Good.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mx.
assert(Pc:P(set_locals ls(dec_clock x)))by exact(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Live).
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here En)as Whole.
pose proof(YaN _ _ _ _ Whole)as Later;rewrite Run,E in Later;cbn[snd]in Later.
pose proof(Yqt _ _ _ _ _ _ Lc Path)as Lq.
destruct(Yk5P f Write)as[-> |[-> | ->]].
+ exact(Writer q(strlit "recover_authority")xs x body ls rt o0 z(or_introl eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
+ destruct(Yfz6 s x q xs Path Here)as(ls1 & body1 & rt1 & rv & z1 & Enr & Er & -> & -> & Nz).
exact(WarmStep ls1 body1 rt1 rv z1 body ls rt o0 z Enr Er Nz(ex_intro _ q Path)En E Good Ps Pc).
+ exact(Writer q(strlit "validate_authorization_checks")xs x body ls rt o0 z(or_intror eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
Qed.

Theorem YbAK {F}(sc u:state 64 F)q args fn ll shape(owns:word 64->N->Prop) (P:word 64->state 64 F->Prop):
mapped u ->lreach Ymj sc q u ->YJ q(strlit "validate_authorization_checks")args ->
QJ.entry_call u(strlit "validate_authorization_checks")args fn ll shape ->
(forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P key x ->P key y) ->
(forall p ls rt rv z b loc sh v t,
QJ.entry_call sc(strlit "recover_authority")[Ytu]p ls rt ->
evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
lreach Ymj sc YPL w ->
QJ.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh ->
evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) ->
exists key,rv=ValWord key /\P key t /\
Yb5 20(Ykn owns key)key) ->
let entry:=set_locals ll(dec_clock u)in
exists key,Ya u(strlit "rec")key /\Ya entry(strlit "authority")key /\
P key entry /\Yb5 20(Ykn owns key)key.
Proof.
intros Mu Path Here Enter Same Warm entry.
destruct(YlG5 sc u q args Path Here)as(-> & p & ls & rt & rv & z & b & loc & sh & v & t & Enr & Er & Nz & At & En & Run & EndRun).
destruct(Warm p ls rt rv z b loc sh v t Enr Er Nz At En Run)as(key & Erv & Pt & Q).
assert(Fv:FLOOKUP Yi(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(Yh guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
destruct(Ydi u _ _ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mu)Enter Fv eq_refl eq_refl)as(arg & _ & A & K).
assert(Rec:Ya u(strlit "rec")key).
{ unfold Ya;rewrite EndRun;cbn[set_locals set_var locals];now rewrite FLOOKUP_UPDATE,Erv. }
cbn[eval lookup_kvar]in A;unfold Ya in Rec;rewrite Rec in A;injection A as <-.
subst u;exists key;exact(conj Rec(conj K(conj(Same key t entry Mu eq_refl eq_refl eq_refl Pt)Q))).
Qed.
End QbUq.

Module QdJd.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QU Qnf Q93 Qcr Qcw Qd9 Qa3 QdP QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.

Import QLQ QaM Qtr Qavy Qam Qao Qqw.

Import Qagk QaC QaY Qiu QTF Qol Qro QT QQ Qab QN QZ Qac QaiF QYx QbT Qaq.
Import SourceSemantics Parameters.

Import QXd Qag Qbv QaW QlG QY Qao.
Open Scope N_scope.

 
Theorem Yk5H {F}(s t:state 64 F)key0:
mapped s ->Ya s(strlit "authority")(n2w 0) ->evaluate(YB0,s)=(None,t) ->
Ya t(strlit "authority")key0 ->key0<>n2w 0 ->
lreach YB0 s Ymj s /\
exists check fn ll shape ok y,
lreach Ymj s Y46 check /\
QJ.entry_call check(strlit "validate_authorization_checks")[Ytu;Var Local(strlit "rec")]fn ll shape /\
Ya check(strlit "rec")key0 /\
evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) /\
Yx t=Yx y /\memaddrs t=memaddrs y /\be t=be y /\clock t<=clock y.
Proof.
intros Ms Zero Run Chosen Nz.
destruct selection_ast as(A & B & C & Dd & E & G).
assert(Diff:s<>t)by(intros <-;unfold Ya in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
pose proof Run as Run0.
rewrite A in Run;destruct(YaTN _ _ _ _ Run Diff)as(Edge1 & Next).
rewrite B in Next;destruct(YaTN _ _ _ _ Next Diff)as(Edge2 & Capture).
assert(Path:lreach YB0 s Ymj s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(YIA _ _ _ _ _ s t Capture)as Tick.
pose proof Capture as Capture0.
destruct(Yhj _ _ _ _ _ _ _ Capture)as(vs & body & ls & rt & val & z & endst & Args & Look & Recover & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(YkB,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as E1 _ E3;subst body rt|discriminate].
assert(Enr:QJ.entry_call s(strlit "recover_authority")[Ytu]YkB ls One)by(exists vs;auto).
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in *.
pose proof Tail as Tail0.
unfold Ya in Chosen;rewrite YbtR in Chosen by discriminate.
assert(MidZero:Ya mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros <-;unfold Ya in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite Dd in Tail;destruct(YaTN _ _ _ _ Tail Diff2)as(Edge3 & Sequence).
destruct(YKe _ _ _ _ Sequence)as(check & Warm & Checked).
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(YeV kk(YPL,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
pose proof Checked as Checked0.
rewrite E in Checked;pose proof(YIA _ _ _ _ _ check _ Checked)as Tick2.
destruct(Yhj _ _ _ _ _ _ _ Checked)as(vv & fn & ll & shape & ok & y & fin & Args2 & Look2 & RunV & Accept & ->).
rewrite YbtR in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in *.
assert(ZeroLast:Ya last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros <-;unfold Ya in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(YaTN _ _ _ _ Accept Diff3)as(_ & Assign).
pose proof Assign as Assign0.
destruct(YanP _ _ _ _ Assign)as(w & Read & Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as <-;injection Chosen as ->.
split;[exact Path|].
exists check,fn,ll,shape,ok,y.
assert(At:lreach Ymj s YaDz mid).
{ eapply lrs;[apply lr0|rewrite C;exact(l_cont _ _ _ _ _ s _ _ _ _ _ Enr Recover eq_refl eq_refl)]. }
split.
- rewrite Dd in At;eapply lrs;[eapply lrs;[exact At|exact Edge3]|apply l_seqr;exact Warm].
- split;[exists vv;auto|].
split;[unfold Ya;rewrite Keep;exact Rec|].
split;[exact RunV|].
pose proof(path_mapped _ _ _ _ Ms(Yac _ _ _ _ At))as Mm.
pose proof(YP _ _ _ _ Warm Mm)as Mc.
assert(My:mapped y)by exact(YP _ _ _ _ RunV Mc).
assert(Ml:mapped last)by exact My.
pose proof(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Assign Local(strlit "authority")(Var Local(strlit "rec")))eq_refl last fin _(proj1 Ml)Assign0)as Df.
destruct(evaluate_invariants _ _ _ _ Assign0)as(Dfm & _ & Bfm & _).
pose proof(evaluate_clock _ _ _ _ Assign0)as Time.
exact(conj Df(conj Dfm(conj Bfm Time))).
Qed.
End QdJd.

Module QbUr.
Import QdJd QadC.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QU Qnf Q93 Qcr Qcw Qd9 Qa3 QdP QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.

Import QLQ QaM Qtr Qavy Qam Qao Qqw.

Import Qagk QaC QaY Qiu QTF Qol Qro QT QQ Qab QN QZ Qac QaiF QYx QbT Qaq.
Import SourceSemantics Parameters.

Import QXd Qag Qbv QaW QlG QY Qao.
Open Scope N_scope.


Import Qa4z Qa5O Qbba Qbr QDn QaR Qh5 Qdp.
Lemma Yf4A {F} g body(s t:state 64 F)o:
evaluate(If g body Skip,s)=(o,t) ->
s=t \/lchild(If g body Skip)s body s /\evaluate(body,s)=(o,t).
Proof.
intros Run;destruct(YbfV _ _ _ _ _ _ Run)as[(w & V & E)|(_ & ->)];[|now left].
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- right;exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as _ Eq;exact(or_introl Eq).
Qed.

 
Theorem Ybyk {F}(head last:state 64 F)r(P:state 64 F->Prop)lower
(owns:word 64->N->Prop)(Ext:word 64->state 64 F->Prop):
mapped head ->evaluate(Ygk,head)=(r,last) ->YaU r ->lower<=clock last ->
(forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall s o t,lreach Ygk head Ymj s ->
evaluate(Ymj,s)=(o,t) ->YaU o ->lower<=clock t ->P s ->P t) ->
(forall s check fn ll shape ok y key,
lreach Ygk head Ymj s ->P s ->
lreach Ymj s Y46 check ->
QJ.entry_call check(strlit "validate_authorization_checks")[Ytu;Var Local(strlit "rec")]fn ll shape ->
Ya check(strlit "rec")key ->key<>n2w 0 ->
evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) ->lower<=clock y ->
Ext key y /\Yb5 20(Ykn owns key)key) ->
(forall key s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->mapped s ->Ext key s ->Ext key t) ->
(forall m key o y,lreach Ygk head YiC m ->
Ya m(strlit "authority")key ->key<>n2w 0 ->
Ext key m ->Yb5 20(Ykn owns key)key ->
evaluate(YiC,m)=(o,y) ->YaU o ->lower<=clock y ->P m ->P y) ->
P head ->P last.
Proof.
intros Mh Run Flow Cut Same Capture Post Carry Body Init.
refine(YgZN head last r P lower Mh Run Flow Cut Same _ Init).
intros s o t Lex Site Out Time Ps.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lex))as Ms.
destruct selection_shapes as(_ & _ & _ & _ & Shape & _).
pose proof Lex as L;rewrite Shape in L.
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Test.
assert(Keep:forall m z,evaluate(YB0,s)=(z,m) ->YaU z ->lower<=clock m ->P m).
{ intros m z E Fin T;destruct selection_ast as(A & B & _).
rewrite A in E,Test;destruct(Yf4A _ _ _ _ _ E)as[<-|(Edge & E1)];[exact Ps|].
pose proof(lrs _ _ _ _ _ _ Test Edge)as Next.
rewrite B in E1,Next;destruct(Yf4A _ _ _ _ _ E1)as[<-|(Edge2 & E2)];[exact Ps|].
exact(Capture s z m(lrs _ _ _ _ _ _ Next Edge2)E2 Fin T Ps). }
refine(Yg3K s t o P lower Ms Same _ _ _ Site Out Time Ps).
- intros z m E Fin T _;exact(Keep m _ E Fin T).
- intros m E T _;exact(Keep m None E Logic.I T).
- intros m key z y Sel K Nz Pm Ev Fin Lo.
pose proof(evaluate_clock _ _ _ _ Ev)as Cm;change(clock y<=clock m)in Cm.
pose proof(Ye5V head s(proj1 Mh)Lex)as Zero.
destruct(Yk5H s m key Ms Zero Sel K Nz)
as(At & check & fn & ll & shape & ok & v & Path & En & Rec & Eval & Eq & Dom & Byte & TimeV).
destruct(Post s check fn ll shape ok v key(Yqt _ _ _ _ _ _ Test At)Ps Path En Rec Nz Eval ltac:(lia))as(Hv & Q).
pose proof(path_mapped _ _ _ _ Ms(Yac _ _ _ _(Yqt _ _ _ _ _ _ At Path)))as Mc.
pose proof(Carry key v m Eq Dom Byte(YP _ _ _ _ Eval Mc)Hv)as Hm.
assert(Guard:eval m YapG=Some(ValWord(n2w 1))).
{ rewrite(Ydir m key K);destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Sel))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
exact(Body m key z y(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard))K Nz Hm Q Ev Fin Lo Pm).
Qed.
End QbUr.

Module QbZL.
Import Qazu QSR Qalz Qj8.
Import QavX QZB Qaiq QOx.
Import Qbqc.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.


Import QrW QLQ.

Import SourceSemantics Parameters.
Import Qzv Q5V Qamv QalT Qes Qm9 Qfn Qiu QDi QbI QZ Qad Qae Qbg.

Import Qqw Qa3 QKu Q3N.

Import Qagl QAw QadI QatF Qap Qb1.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QatG Qagk QaFH Qazq QXd QdP Qh5.
Local Example accepted_calls:
allcalls(strlit "recover_authority")YiC=[] /\
allcalls(strlit "validate_authorization_checks")YiC=[].
Proof. vm_compute;split;reflexivity. Qed.

Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=YkI written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA s msg) /\
Yh0 s written second /\forall a,watch a ->memory s a=memory head a.

Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u /\Yc4 u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YG ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem accepted_body_run(m last:S)r:
mapped start ->reached QG.entry_call start Ygk head ->
lreach Ygk head YiC m ->
evaluate(YiC,m)=(r,last) ->YaU r ->lower<=clock last ->
(forall q f xs u b ls rt o t,YKo f=true ->
f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->
lreach YiC m q u ->
YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->live call ->live t /\(Track call ->Track t)) ->
live m ->live last /\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x /\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls & Rs) & J0);split.
2:{ intros First;destruct(J0 First)as(A & C & L & Fee & St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YDq s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YKo f=true ->
lreach YiC m q u ->
YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(Yfo _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old & J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post & J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,Yal1 q=true ->lreach YiC m q s ->evaluate(q,s)=(o,t) ->
YaU o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout & Tables & Pair & Words) & _ & (Cold & Cache) & Fields) & Rows0) & J0);pose proof(Yac _ _ _ _ Lex)as Visit.
pose proof(Ya7x start s q(proj1 M)(Yn _ _ _ _ _ _ Global(Yn _ _ _ _ _ _(Yac _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(Ybxn s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)
as(hp & mid & fin & H & Site & Dst & Pub & End & Live & Top & Size & Cells & Names).
pose proof(Yac _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(YvM s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(Ymq _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+ intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+ intros c Fit;apply Cells;now left.
- apply(Yvn s mid written second hp _ Pair H Top(Ymq _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite <- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns
(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))
D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0
(Names journal_key ltac:(discriminate))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Lim & _).
pose proof(Yl8 s h0 hp H0 H)as Eq0;subst h0.
refine(YGS s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48
H Top(Ymq _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_
D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+ intros k[->| ->];apply Names;discriminate.
+ intros a Low _;apply Cells;now left.
- refine(YwK s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned
H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)
(Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+ intros a Low _;apply Cells;now left.
+ unfold Yj;apply Cells;right.
destruct rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz & Cap);change(w2n(Yaa hp(n2w 24))<=scratchStart)in Cap.
rewrite Yq by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach YiC m YUZ mid)by(exact(Yqt _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEG YUZ mid Joint(fun _=>false)YbhS Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(Yqt _ _ _ _ _ _ At V)as Caller.
pose proof(Yac _ _ _ _ Caller)as VC.
pose proof(YbQ _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaN _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(YbLr f Write)as(W & Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia)
(Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YP _ _ _ _ Pub Mm) (f_equal(@Yx _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(Ybyl m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.
End QbZL.

Module Qa53.
Import QaD.
Import QaM5 Qbsn Qalz Qalh.
Import Qf8.
Import QbZz Qaz6.
Import QaXg QavX QbZA QZB.
Import QbZC QdI.
Import Qd7.
Import QbZE QaOI QaDV.
Import Qay9 QpP.
Import Qbsm QbZF Qau.
Import QbUp Qa0f.
Import QatG QbK9 Qcr Qh5.
Import Qazq QXd QbZH.
Import QbxH Qah Qba.
Import QdJc QwC.
Import Qazu QbZI Qby QCM QaA Qas.
Import Qih.
Import Qbso.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Q7n QuT Qns Qyc QpM QND Qao Qc5 Qce QbU QIZ QNo QsJ Qb1 Qbq Qau Qov Qm9 Qes Qfn QAE QaG QhX QcU Qic QaR QHV Qagy QhK QaA QbC Qas QgA QfG Qaq Qfc QdE Qkj Qbo Qad QY QZ Qae QW8 QFx QhJ Qjn Qaq5 QeG QaE Qcl QaM QdH Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qab QaQ Qft QU Qaj Qai Qbg Qbl Qcx ProtectedGlobal Qah Qa2.
Import QyY Qaeq Qar6 QFs.
Import QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qard QarN Q9P Qht Qcp QQP QaE Qawr Qast QFo Qy7 QHM QHN.
Import Qawc Qain QavR QavS QatY Qal7 QN5 Qan1 QarO Qars Qama QbC.
Import Qap.

Import Qagl Qzv Q5V.
Import QAV.
Import QakU Qajs Qagx Qar Qaq QYx Qaio Qa3 QKu Qalv QIq QDZ.
Import QbZK Qaub QaIa.
Import QaPx QaEm QN6 QLQ QDi Q3u QSP QrW QbI Qiu Qbr QcZ Qac.
Import QdZ Qan.
Import QaQN QgA QaR QaN Qai QhK QP6.
Import QKV QsF.
Import QWB Qkj Qaeh Qaa7 Qbg.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QaNE QwC.
Import QaIZ QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QaHG QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Import QbP1 QOr QadC Qdp QlG QbDF Qay6 Qes.
Import QbUq QbUr QbZL Qagk QaRf QdP Qa3 Qzv QLQ Qqw.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition joint_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycy call ->Yx call=Yx after ->
(exists depth,reached Yax after YaX depth /\Yx depth=Yx after /\reached YaX depth Ycy call) ->
YD call frame ->YzE after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env /\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YEZ head Yl3 written 20 24 second ->Yyf head second upper 20 24 ->Data frame head ->YSS call head written ->
reached Ycy call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaU r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last /\(loop_rollback bs tx log fence head ->loop_rollback bs tx log fence last) /\forall a,Yit frame msg tab a ->memory last a=memory head a.

Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->Yho start pl ->w2n YF<=w2n pl ->
owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->
w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
mapped start ->reached QG.entry_call start Yax after ->
opened_child_layout after frame ->Ysb after msg bs ->
YOT after msg stop ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
YbA after msg) ->
process_cache_exit start after bs arr tx msg fence first packet ->
YbH bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p x,reached Yax after p x ->Ybt x log) ->
Yc4 after tx ->
joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth & ToDepth & EqDepth & ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbg.reached_byte_order _ _ _ _ Global),(Qbg.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yyt after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter
(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan & CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr & Low & High & _);unfold sourceBase in Low;lia).
destruct(YaTl call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns
Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory & _ & Lookup & IndexCover).
pose proof(YaTm written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base
(Yacg head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.

pose proof(proj1(proj1 Scan))as(hp & os & fs & ws0 & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold Yo in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as <-.
destruct FreeHead as(w & (Field & Head) & BeforeTab & MsgB & TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as <-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yy<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA & _)];[|left;lia].
exact(Y4X frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YE bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower Yax after msg packet Yax after D Origin(reached_root _ _))as(bs0 & Bs0 & Key0).
rewrite Bs in Bs0;injection Bs0 as <-;exact Key0. }
assert(Link:Yj head msg 152=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yj head tab 72=Word(n2w 0)).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yj head frame 168=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold Yj;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo & Hi & _);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x /\Yc4 x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key /\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Ykn owns key)hp second watch frame owns(Extra key)x /\Yc4 x tx).
set(P:=fun x=>P0 x /\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x /\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(Ykn owns key)L0 x y
(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YDq x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Ykn owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',
lreach Ygk head Ymj sc ->
QJ.entry_call sc(strlit "recover_authority")[Ytu]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
(exists q,lreach Ymj sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yaf o' ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in
P sc ->exists key,rv=ValWord key /\
Ext key t' /\Yb5 20(Ykn owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q & Path)En Run Fin live(Old & J0).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))as Rc.
pose proof(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Path))as Ru.
assert(Cur:YD u frame).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite <-E in WarmStep.
destruct(WarmStep(Yn _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)
Sub Order Link Free TabHead Cur En Run Fin Old)as(k0 & V0 & Live0 & RowsK & Query0 & J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }

pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y
(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YDq x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Ybum after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Yacg head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result & Ry) & J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:YZ y bs tx msg fence first owns).
{ exact(Yd4 y bs tx msg fence first(Ykn owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y
(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Ykn owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop),
(forall b0 len,owns b0 len ->R b0 len) ->
reached Ycy call b entry ->mapped entry ->
(forall field x,reached b entry(YkU field)x ->field<>transaction_code ->
exists key,Ya x(strlit "addr")key /\Yb5 20 R key) ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)
by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)
lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_ & <-).
pose proof(Yn _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(proj1 Mcall)
(eq_refl:keeps_key sk_key Ydm Ycy=true)Inside));exact Key. }
assert(Child:YD x frame).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key /\YZ sub bs tx msg fence first Kx /\Yb5 20 Kx key
end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];
match type of Visit0 with
| reached _ _(YkU ?field)_ =>
destruct(Keys field x Visit0 ltac:(discriminate))as(key & Name & Query);
exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))
end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite <-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth
(Yn _ _ _ _ _ _ ToCall(Yn _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW & NextW).
split;[exact PostW|].
intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }

assert(ReadStep:forall q f xs u b ls rt o y selected,
let R:=Ykn owns selected in YKo f=true ->List.In f loop_readers ->
lreach Ygk head q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->
let entry:=set_locals ls(dec_clock u)in
evaluate(b,entry)=(o,y) ->Yaf o ->lower<=clock y ->
(f=strlit "get_code" \/exists key,Ya entry(Ya53 f)key /\Yb5 20 R key) ->
E0 selected entry ->E0 selected y /\(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(YkU field)x ->field<>transaction_code ->
exists key,Ya x(strlit "addr")key /\Yb5 20 R key).
{ intros field x Vis Ne.
rewrite(Qcr.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(YbnG entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc & Keep).
destruct Addr as[Bad|(key & Nm & Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)
input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time
(Yn _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }

assert(Validate:forall sc q u xs b ls rt o y,
lreach Ygk head Ymj sc ->P sc ->
lreach Ymj sc q u ->YJ q(strlit "validate_authorization_checks")xs ->
QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yaf o ->lower<=clock y ->
exists key,Ya u(strlit "rec")key /\Ext key y /\Yb5 20(Ykn owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yqt _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lq))as Mu.
destruct(YbAK sc u q xs b ls rt owns Ext Mu Path Here Enter Carry
(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>
Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz
(ex_intro _ YPL Path0)En Run Logic.I Old))
as(key & Name & Arg & Live & Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key
ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)
Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok & J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_ & _ & _ & Words) & DataLast) & _) & J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(Ybyk head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(YboM head sc y o lower P(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+ intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
* pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite <-E in StepR.
split.
1:exact(StepR(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite <-E in Ret.
exact(Ret(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix
ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs
(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
* destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key & _ & Result & _).
exact(Drop key z Result).
+ intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key & _ & Res & _);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y46 check[Ytu;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y
Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' & Name' & Result & Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as <-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=Ykn owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y /\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key)
(Inc _ _ Own)Order Rec Outside m y o M(Yn _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yqt _ _ _ _ _ _ Lex Path)as Lq.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YD u frame)by(unfold YD;rewrite G;exact Active).
destruct(Yps f)eqn:Fee.
+ destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)
Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF & KeepF).
split;[exact PostF|].
intros(A0 & B0 & L0 & F0 & S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+ destruct(classic(f=strlit "get_code"))as[->|Ncode].
* exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
* destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiQ _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(Ybof head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(YbBq f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];
try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v,
(forall a len,R a len ->R0 a len) ->
(p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->
reached Ycy call p x ->Ya x(strlit "addr")key ->Yb5 20 R0 key ->
evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in
live x ->Yc4 x tx ->(live y0 /\Yc4 y0 tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)
input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX
(Yn _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(YaVJ _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)
input ctxt s0 k lower x nextstate key rv D E U Pa(Yn _ _ _ _ _ _ Global VisX)ClockX
(JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall VisX)))
Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX & KeepX & TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qau.Yad _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out
M Base0 Global(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec
(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link
(fun x AtX=>JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(Yaig m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qcr.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcG u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaN _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(Yn _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg
ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiQ _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qau.Yad _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0 & _ & _ & _).
pose proof New as(_ & _ & (_ & Hi) & _).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
q xs b rt out upper key watch frame owns M Base0(Yn _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name
ltac:(lia)Outside Rec Prior Below)as(PostT & _ & KeepT).
exact(conj PostT KeepT).
Qed.

Theorem split_authorization_loop after frame:
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
joint_authorization_loop after frame ->
cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame /\
journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & _ & Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH & Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & J & _).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End Qa53.

Module QaZd.
Import QgD Qa1o.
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
Import SourceSemantics Parameters.
Import panLang.
Import QbT QY QaE Qcy Qdp QahZ QkL Qlr Qlv QcY QN Qaq Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QaR Qb9 QOH QMJ.

Definition YepV(s:state 64 HostMemory.HostMemory)bs tx msg fence first:=
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\Yj s msg 32=Word ptr) \/
(Yyg s msg /\exists key extra,Yj s msg 32=Word key /\
YZ s bs tx msg fence first extra /\Yb5 20 extra key).




Lemma Yc5J(s:state 64 HostMemory.HostMemory)bs tx msg fence first(owns:word 64->N->Prop):
YZ s bs tx msg fence first owns ->
YepV s bs tx msg fence first ->
exists wider:word 64->N->Prop,
YZ s bs tx msg fence first wider /\
(forall b len,owns b len ->wider b len) /\
((exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\Yj s msg 32=Word ptr) \/
(exists key,Yj s msg 32=Word key /\aligned 3 key=true /\w2n msg+176<=w2n key /\Yb5 20 wider key)).
Proof.
intros R[Low|(Place & key & extra & Name & T & Q)].
- exists owns;auto.
- exists(fun b len=>owns b len \/extra b len).
split;[exact(YhY s bs tx msg fence first owns extra R T)|split;[auto|]].
destruct(Place key Name)as(A & L).
right;exists key;refine(conj Name(conj A(conj L(conj(proj1 Q)_)))).
intros a At;destruct(proj2 Q a At)as(b & len & Claim & Cell).
exists b,len;exact(conj(or_intror Claim)Cell).
Qed.
End QaZd.

Module Qbcy.
Import QiH Qaf.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import QbN.
Import Qca QAI QaY.
Import Qa1 Qf2 Qa5.
Import Qbj Qdu QbmG.

Import Qdi Qb6 QG9.

Import Qoc Qaeo QbDo QbE Qcy Qc6 QaQ Qaa QG QJ Qac QiS.

Lemma YjU3 {F}(s t:state 64 F)k:
code s=Yi ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->clock t<clock s.
Proof.
intros C E W.
destruct(YatD _ _ _ _ _ _ _ E W)as(v & fin & b & [= <-] & Body & B & -> & K).
destruct(YaaR _ _ _ _ _ Body B)as(mid & j & h & Select & J & Finish & H & ->).
destruct(YaBe _ _ _ Select J)as[(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- pose proof(evaluate_clock _ _ _ _ Select)as Pre;change(clock mid<=clock s)in Pre.
assert(On:eval mid(Cmp NotEqual(Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite D;reflexivity).
destruct(Ydcv _ _ _ _ _ _ On Finish H)as(q & Selected & Q & _).
destruct(YaaR _ _ _ _ _ Selected Q)as(u & a & rest & Skip & A & Remaining & R & _).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(YaaR _ _ _ _ _ Remaining R)as(z & c & d & Epi & Cost & Branch & U & _).
pose proof(Y0O _ _ _ _ _ Epi)as Pos.
destruct(YBG _ _ _ _ _ Epi Cost)as(vs & p & ls & sh & rv & last & g & Args & L & Run & G & -> & _).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock mid-1)in Le.
pose proof(evaluate_clock _ _ _ _ Branch)as End;change(clock fin<=clock last)in End.
change(clock fin<clock s);lia.
- pose proof(evaluate_clock _ _ _ _ Finish)as End;change(clock fin<=clock u)in End.
pose proof(Y0O _ _ _ _ _ Call)as Pos;change(clock s<>0)in Pos.
destruct(YQv _ _ Call)as(byte & Byte).
destruct(YgY(Ybj(Ya2 s)pc)u _ n C Byte Call N)as(z & q & Q & [(rv & Run & -> & _)|(exn & l & Run & Handler & _)]).
+ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
change(clock fin<=clock z)in End;change(clock fin<clock s);lia.
+ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
pose proof(evaluate_clock _ _ _ _ Handler)as L;change(clock u<=clock z)in L.
change(clock fin<clock s);lia.
Qed.

Lemma YdSU {F}(s t x:state 64 F)rv:
code s=Yi ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
QbE.driver_prefix s x ->Yal Yap x=true ->
clock t+2<=clock x.
Proof.
intros C E Prefix Guard.
destruct(YaQ YI driver s)as(k & K).
destruct(YaDW _ _ _ _ E K)as(fin & j & Trace & _).
destruct(YeSC s fin x j Trace Prefix)as(n & T).
inversion T as[st Off|st y last h rest On Run Work More];subst.
- unfold Yal in Guard;rewrite Off in Guard;discriminate.
- pose proof(Ycf s x Prefix)as At.
destruct(YeF x Guard)as(w & G & NZ & Tick).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G NZ Tick))as Inside.
pose proof(YBe _ _ _ _ Inside)as Clock;rewrite E,Run in Clock;cbn[snd]in Clock.
pose proof(YjU3 _ _ _(YN _ _ C _ _ Inside)Run Work)as Lt.
change(clock y<clock x-1)in Lt;lia.
Qed.
End Qbcy.

Module QvW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QoW Qk6 QiF QhR QpE QdA QY Qa1 Qbj QaE Qaj Qc6 QbE Qa5 QQ QaQ Qcy Qai QaH QJ QiS Qp8 QaR5 QN QG Qay Q6b Qaw QT Qau Qb4U QaN QcL Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QaKo QaAV QrF QaR5 Qbh.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QnE Qxc Qae QaG.
Definition ordinary_range_debits(start:state 64 HostMemory.HostMemory)lower:=
forall head x y,reached QG.entry_call start driver head ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<clock y ->Yq7 head(clock y) ->YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
YbHo(dec_clock x)y j ->YAz y base /\YDJ x y credit.

Definition ordinary_range_roots(start:state 64 HostMemory.HostMemory)lower:=
forall head,reached QG.entry_call start driver head ->lower<clock head ->
Yln(Qcy.YcY head).


 
Import Qbcy Qum Qaf.

 
Lemma ordinary_prefix_meter s(G:S->Prop)x cut:
live_history G s x ->cut<clock x ->YjL s cut G ->
forall Inv,YjL s(clock x-1)Inv.
Proof.
intros Hist T Fuel Inv z P On Time _.
exact(Fuel z P On ltac:(lia) (YbqR G s x Hist z P ltac:(lia))).
Qed.

Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Variables(s0:S) (k:N).
Local Abbreviation start:=(set_clock k s0).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Entry s x:=(ordinary_storage_entry start s x bs pl rows n bo arr tx log buf dir msg fence first owns G).

Definition ordinary_entries(s:S) :=
forall x,live_history G s x ->Yal Yap x=true ->lower+1<clock x ->
(forall Inv,YjL s(clock x-1)Inv) ->Entry s x.

Theorem ordinary_meter_heads input ctxt s finish out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
mapped start ->reached QG.entry_call start driver s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(driver,s)=(Some(panSem.Return out),finish) ->lower<=clock finish ->
G s ->ordinary_entries s ->ordinary_range_roots start(lower+1) ->ordinary_range_debits start(lower+1) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros D M Root U P RunDriver EndDriver Live Build Roots Due.
assert(Block:forall x:S,G x ->Yagv x).
{ intros x(((hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _) & _) & _).
exists bs;split;[exact Bs|change(w2n Yy)with scratchStart in Hi;lia]. }
assert(Move:Yb0N start s(lower+1)G(YbL start)).
{ intros x y Pfx On Run Next Time Hist A B Prev.
exact(Due s x y Root Pfx On Run Next Time Prev). }
enough(Fuel:YjL s(lower+1)G).
{ split;[|exact Fuel].
intros x Hist Guard Time.
pose proof(YdSU s finish x out(YN _ _(proj1 M)_ _ Root)
RunDriver(YRY G s x Hist)Guard)as Tick.
exact(Build x Hist Guard ltac:(lia) (ordinary_prefix_meter s G x(lower+1)Hist ltac:(lia)Fuel)). }
intros last Past On End History.
pose proof(YaH _ _ _ _(Ycf s last Past))as Limit.
pose proof(Roots s Root ltac:(lia))as Seed.
assert(Prev:Yq7 s(clock last-1)).
{ refine(Ydzr input ctxt s0 k s(lower+1)G(clock last-1)D M Root _ _ Seed ltac:(lia)_ _ Move).
- intros p w f args b ls sh C0 S0 A E B;exact(U p w f args b ls sh C0 S0 A E ltac:(lia)).
- intros tag w sp fp S0 B;exact(P tag w sp fp S0 ltac:(lia)).
- intros x Prefix Guard Time.
pose proof(YbqR G s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E L Succ];subst x.
+ destruct(Block s Live)as(w & WordAt & Small);exists w;exact(conj WordAt Small).
+ exact(Block b(Succ Guard)).
- intros c Le Fuel x H Guard T.
exact(proj1(proj1(proj1(Build x H Guard ltac:(lia) (ordinary_prefix_meter s G x c H T Fuel))))). }
exact(YXL s _ G Prev last Past On ltac:(lia)History).
Qed.
End Driver.
End QvW.

Module Qcc5.
Import Qab Qaa.
Import Qaj QaN.
Import Quh Qam1 QadH Qau Qc6 QbQ Qac Qxg Qmz QqV Q59 QbE Qaa5 QPM.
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
Import QaA Qfm Qho QjJ Qas Qcj Qh8 QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo Qag Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr QkL Qlr Qlv QcU QcY QaR QN Qih QG Qaz QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS Qlc QbE QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi Qcx.
Import Qje Qacv Qvw QZ6 Qi0 QeX QlI Qjy QJ Qoq.
Import Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh Qgp QMf QbC Qep Qcz Qano Qcc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

 
Theorem YdJe input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:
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
YjL s lower L ->
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a lower ->L a ->
(List.In(w2n op)Yfi ->Y6b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
Ya9 start pl ->Ygo start driver s ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
L s ->
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->Ydx L s a lower ->L a ->forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->evaluate(YfB,ep)=(None,b) ->G ep ->
Yass bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) ->
YaBA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower ->
forall x,QbE.driver_prefix s x ->Yal Yap x=true ->lower<=clock x ->live_history L s x /\L x.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch Nib Under SubR Init Inputs Restore.
pose proof Dispatch as Dispatch0;clear Dispatch.
assert(Dispatch:(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a(lower+1) ->L a ->
(List.In(w2n op)Yfi ->Y6b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower))).
{ intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O.
exact(Dispatch0 a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(YlB _ _ _ _ O)). }
assert(Map:mapped start)by exact(conj Code(YQ _ _ _ D)).
pose proof(YaX1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
pose proof(Yart bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s lower
D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch)as Step.
destruct(YcH _ _ _ U P)as(Up & Sp).
assert(Earlier:YaJO start s(lower+1+1)bs tx msg fence first(payment_history L s)).
{ intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)). }
destruct(Seeds lower(N.le_refl _))as(Ready & Auth & Prologue & Seed & Light & LaunchReady & Layout & Clean).
assert(Heads:forall x,live_history L s x ->Yal Yap x=true ->lower+1+1<=clock x ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(proj2(Yaav bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s(lower+1)D Up Sp(fun h B=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _ _ _ Earlier _)).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intro T;exact(Entry ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(pre & Past & On & Cut & Same & Hist)Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(EarlierTime:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)
(ex_intro _ pre(conj Past(conj On(conj EarlierTime(conj Same Hist)))))Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
assert(Ext:forall x,live_history L s x ->Yal Yap x=true ->lower+1<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x).
{ intros x0 Hist0 On0 Time0.
refine(YWo input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L
D At _ _ Entry(fun x Hist On Time=>proj1(proj2(Heads x Hist On Time)))
(Yb3D input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L
D At Up Sp(N.le_trans _ _ _ Sponge Low)_ _
(YcyG start s lower bs pl rows n bo arr tx log buf msg fence first L Map Fuel _ _))
x0 Hist0 On0 Time0).
1,3:exact(proj1 Geo).
1,2:destruct Geo as(_ & A & B & C & _);lia.
- intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e & r & tail & root & stack & Exec & _ & _ & _ & _ & Buf & _).
change(Yab(Yl a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YD in E,Active.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in Active;injection Active as <-;exact Buf.
- refine(YbFQ input ctxt s0 k s lower lower bs pl rows n bo arr tx log buf msg fence first floor owns _
D At(N.le_refl _)Up Sp Bound Geo(N.le_trans _ _ _ Sponge Low)Query0 Journal _ Heads Light LaunchReady _
(Yblp input ctxt s0 k lower lower s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At(N.le_refl _)Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))).
+ intros z((R & Link) & _).
exact(conj(proj1 R)(conj(Yd8 z bs tx msg fence first _ owns(proj1 R)Sub)Link)).
+ intros x Past On Time X Hx a u op Same Path Fetch No W Call T.
exact(Pass x Past On ltac:(lia)X Hx a u op Same Path Fetch No W Call ltac:(lia)). }
assert(Chained:forall x,live_history L s x ->Yal Yap x=true ->lower+1<=clock x ->exists ev rec tail,YaK x ev rec tail).
{ intros x Hist On Time.
destruct(proj1(proj1(proj2(Yaav bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Step Dispatch)x Hist On Time)))
as(ev & rec & tail & root & stack & Exec & _ & Spill & _).
pose proof(proj1 Exec)as(E & Cur & _);exists ev,rec,tail;exact(conj E(conj Cur Spill)). }
assert(Stored:forall a,Ydx L s a lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x & Past & On & Time & Same & Hist).
destruct(Chained x Hist On Time)as(ev & rec & tail & Chain).
exists((ev,rec)::tail);exact(YiB bs pl rows n bo arr tx log buf msg fence first x a _ Same(Ext x Hist On Time ev rec tail Chain)). }
assert(Sites:YYj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower).
{ refine(YaV1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower M Own Room SubR Geo Stored Restore _ _).
- intros a Hit Names.
refine(YGG input ctxt s0 k lower Ybv a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U P Nib Sponge Low Arr Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ At Hit)Room).
+ split;reflexivity.
+ destruct Under as(o & Reach & Dr);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Dr Hit)).
- refine(YaP7 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
driver s s D U P Digit Nib Sponge Low Floor Arr Under At _ Room SubR Bound Geo Empty Target _);[constructor|].
refine(YaQd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance _
(conj Fuel(conj Step(conj Inputs Dispatch0)))).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
exact(Yag1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower M Own Room Init Sites).
Qed.
End Driver.
End Qcc5.

Module Qy6.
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
Import Qmk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

 
Lemma YdAv input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:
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
YjL s lower L ->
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
(Ycel arr tx dir owns)x) ->
(YKp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)start s lower ->
(YapO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)s lower lower /\
(forall x,live_history L s x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L x) /\
(forall x,live_history L s x ->Yal Yap x=true ->lower+1<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) /\
(forall a,Ydx L s a lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) /\
(forall sel,Yf9 sel s ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,Ydx L s a lower ->Yf9 sel a).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel0 Limits Supply.
assert(Map:mapped start)by exact(conj Code(YQ guestAst _ s0 D)).
assert(Block:forall x:state 64 HostMemory.HostMemory,YZ x bs tx msg fence first owns ->Yagv x).
{ intros x(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
exists bs;split;[exact Bs|change(w2n Yy)with scratchStart in Hi;lia]. }
assert(After:w2n log+YH<=w2n tx)by(destruct Geo as(_ & JEnd & Gap & Rest);lia).
pose proof(N.le_trans _ _ _ Sponge Low)as Front.
assert(Facts:forall cut,lower<=cut ->YjL s cut L ->
(YapO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)s lower(cut+1) ->(forall x,live_history L s x ->Yal Yap x=true ->cut+1<=clock x ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L x) /\
(forall x,live_history L s x ->Yal Yap x=true ->cut+1<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) /\
(forall a,Ydx L s a cut ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) /\
(forall sel,Yf9 sel s ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,Ydx L s a cut ->Yf9 sel a)).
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
refine(conj Heads(conj Every(conj Storage _))).
exact(fun sel=>Yb45 s cut bs pl rows n bo arr tx log buf msg fence first L sel M Storage Moves). }
assert(Build:forall cut,lower<=cut ->YjL s cut L ->
(YapO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)s lower(cut+1) ->(Yb62 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)start s cut).
{ intros cut Le Fuel Dispatch.
destruct(Facts cut Le Fuel Dispatch)as(Heads & Every & Storage & Clear).
intros x Hist On T;split;[exact(Heads x Hist On T)|split;[exact(Every x Hist On T)|]].
exact(Limits cut Le Fuel Heads Every Storage Clear x Hist On T). }
pose proof(YdfD bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Supply Build)as Derive.
split;[exact(Derive lower(N.le_refl _)Fuel0)|].
refine(Facts lower(N.le_refl _)Fuel0(Derive(lower+1)ltac:(lia)_)).
intros x Past On Time;exact(Fuel0 x Past On ltac:(lia)).
Qed.
End Driver.
End Qy6.

Module Qa4G.
Import Qa19.
Import Qum.
Import Qaoi.
Import Qaoj Q5v.
Import QsC Qlc.
Import Qxz.
Import QuQ QaW.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Qlq Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye QHk.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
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
Import SourceSemantics Parameters.
Import QaA Qb9 Q8w QbR Qas Qcj QT QU QdI Qb7 Qk7 Qan Qbj QaE Qa5 QQ QaQ Qcy Qai QcO QeG QJ QgK QeW Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qcl Qft QcY QaR QN Qih QG Qbh Qaz QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1 Qa1.
Import QalI Qus Qgp Qae.
Import Qalf Qaly Qamz Qale.
Import QdJ Qar QmO QZs QlT Qdp.
Import Qajx Qam3.
Import QoQ.
Import QZC.
Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq Qcz.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX Qad.
Import Q8z.
Import Qn2 Qmr Qaj1 Qlq QalJ.
Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import Qab Qaa.
Import Qaj QaN.
Import Quh Qam1 QadH Qau Qc6 QbQ Qac Qxg Qmz QqV Q59 QbE Qaa5 QPM.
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
Import QaA Qfm Qho QjJ Qas Qcj Qh8 QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo Qag Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr QkL Qlr Qlv QcU QcY QaR QN Qih QG Qaz QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi Qcx.
Import Qje Qacv Qvw QZ6 QeX QlI Qjy QJ Qoq.
Import Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh QMf QbC Qep Qcz Qano Qcc.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import QuQ.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes /\Yau x) /\Yce x.

 
Theorem Ybvm input ctxt s0 k(head:state 64 HostMemory.HostMemory)high:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start high ->YB QG.entry_call start high ->
Yb3 start high ->code start=Yi ->reached QG.entry_call start driver head ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall x,reached driver head Ycc x ->Ybt x log) ->
YZ head bs tx msg fence first owns ->YiM head msg owns ->
(YmQ(YcY head) ->Yob head bs msg(YcY head)) ->
(forall child,YD head child ->Ybf head child msg) ->
(forall ev,YD head ev ->Ybh head ev 16=0) ->
mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->YmD owns head ->
(high+1<=clock head ->YqW start bs pl rows n bo arr tx log buf msg fence first(YcY head)) ->
YjL head high Live ->
Ya9 start pl ->Ygo start driver head ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len) ->
Live head ->YeO dir(w2n arr+128) (w2n tx)sel head ->Yf9 sel head ->
(forall p len,sel p len ->owns p len) ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
YKp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high ->
(Yb62 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high) /\
(YapO bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high high) /\
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
high<clock b ->Ydx Live head a high ->Live a ->forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->evaluate(YfB,ep)=(None,b) ->
(Ybr ep bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes /\Yau ep) ->
Yass bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns ep high) /\
YaBA bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high.
Proof.
intros D start U0 P0 Seeds HeadCode Site Digit Sponge Low Floor PL Sub Bound Geo Journal Reg Query Initial Links Empty Mhead Own Room Target Entry HeadFuel
Nib Origin SubR Init Selected ClearHead Incl Sizes SupplyAt.
assert(M:mapped start)by exact(conj HeadCode(YQ _ _ _ D)).
pose proof(proj1 Geo)as Before.
assert(After:w2n log+YH<=w2n tx)by(destruct Geo as(_ & A & B & C & _);lia).
assert(Arr:w2n arr+128<=w2n tx)by(destruct Geo as(_ & _ & _ & C & _);exact C).
assert(CatalogFloor:w2n arr+128<=floor)by(destruct Geo as(_ & _ & _ & _ & C);exact C).
assert(Balance:YzG bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(YPE input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head Qcz.finish_body en ->Ybt en log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx & Lx).
refine(history_publication_heap input ctxt s0 k high Qcz.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcz.finish_body en ->Ybt en log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
YpY).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx & Lx).
refine(YV2 input ctxt s0 k high Qcz.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qcz.finish_body en ->Ybt en log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\YpY u v /\Yau v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Ygo start Qcz.finish_body en).
{ destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
exact(proj2(YGG input ctxt s0 k high Qcz.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity)LocalOrigin
(Yn _ _ _ _ _ _ Site Here)Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
 
assert(ReadParts:forall cut,high<=cut ->YjL head cut Live ->
(forall x,live_history Live head x ->Yal Yap x=true ->cut+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->cut+1<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,Ydx Live head a cut ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,Yf9 sel head ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,Ydx Live head a(cut+1) ->Yf9 sel a) ->
(forall a,reached driver head Ybv a ->Ybt a log ->
YD4 a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybv) /\
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel /\
history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:YC QG.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YB QG.entry_call start cut)
by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(YcH _ _ _ Uc Pc)as(Uplus & Pplus).
assert(Sc:Yb3 start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qcz.finish_body en ->Ybt en log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qcz.finish_body en ->Ybt en log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
YpY).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qcz.finish_body en ->Ybt en log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\YpY u v /\Yau v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head Ybv a ->Ybt a log ->
YD4 a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybv).
{ intros a Here Names.
refine(YGG input ctxt s0 k cut Ybv a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl(fun p len S=>proj2(Sizes p len S))
Every(ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcz.finish_body en ->Ybt en log ->
forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->YA b len p ->
YV1 Qcz.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcz.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
b len p(Incl b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M(Qau.Yad _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre & Past & On & Tick & Same & Hist).
destruct(Heads pre Hist On Tick)as((Bank & Keys) & _).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank
(YadN bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:YeO dir(w2n arr+128) (w2n tx)owns a).
{ exact(YMX a dir(w2n arr+128) (w2n tx)sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut(N.le_refl _))as(_ & _ & _ & _ & _ & _ & Layout0 & Clean0).
refine(YaWG bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind
_).
exact(Ya0S bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm
(YaYk bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a b ep cut stop sel OwnedReads ltac:(lia)Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords
(fun en z result child0 rec parent prev EntryE =>
YaV2 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev
OriginA LiveA Heads Every Epi Kind EntryE)
(creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites
(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S))))Incl
Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind
(actual_child_path a ep Done Epi Kind)Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites(fun p len S=>proj1(proj2(Sizes p len S)))Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Incl Site Bound Geo Heads
(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads
(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads Incl(fun p len S=>proj2(Sizes p len S))Stored(ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Uc Pc Site(N.le_trans _ _ _ Sponge PL)CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
exact(conj PublishSites(conj LocalFinish Reads)). }

assert(ReadAt:forall cut,high<=cut ->YjL head cut Live ->
(forall x,live_history Live head x ->Yal Yap x=true ->cut+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->cut+1<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,Ydx Live head a cut ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,Yf9 sel head ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,Ydx Live head a cut ->Yf9 sel a) ->
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel /\
forall x,live_history Live head x ->Yal Yap x=true ->cut+1<=clock x ->
YeO dir(w2n arr+128) (w2n tx)sel x).
{ intros cut Le Fuel0 Heads0 Every Stored ClearCache.
destruct(ReadParts cut Le Fuel0 Heads0 Every Stored
(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a(YlB _ _ _ _ O)))as(_ & Finish & Reads).
split;[exact Finish|].
intros x Hist On T.
exact(YAe Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected
(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads)x Hist On ltac:(lia)). }
pose proof(YdAv bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high
D U0 P0 Seeds HeadCode Site Digit Sponge Low Floor PL Sub Bound Geo Journal Reg Query Initial Links Empty Mhead Own Room Target Balance Entry HeadFuel)as Build.
destruct Build as(Dispatch & Heads & Every & Stored & ClearCache);[|exact SupplyAt|].
{ intros cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T.
destruct(ReadAt cut Le Fuel0 Heads0 Every Stored ClearCache)as(_ & Reads).
pose proof(Reads x Hist On T)as Read.
split;[exact(YMX x dir(w2n arr+128) (w2n tx)sel owns Incl Read)|].
exists sel;split;[exact Read|split;[|exact Incl]].
exact(ClearCache sel ClearHead Sizes x
(ex_intro _ x(conj(YRY _ _ _ Hist)(conj On(conj T(conj eq_refl Hist)))))). }
destruct(ReadAt high(N.le_refl _)HeadFuel Heads Every Stored ClearCache)as(LocalFinish & Reads).
split.
{ intros x H O T;refine(conj(Heads x H O T)(conj(Every x H O T)_)).
pose proof(Reads x H O T)as Read.
split;[exact(YMX x dir(w2n arr+128) (w2n tx)sel owns Incl Read)|].
exists sel;split;[exact Read|split;[|exact Incl]].
exact(ClearCache sel ClearHead Sizes x
(ex_intro _ x(conj(YRY _ _ _ H)(conj O(conj T(conj eq_refl H)))))). }
split;[exact Dispatch|split].
- intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
refine(proj2(LocalFinish a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre & Past & On & Tick & Same & Hist).
exact(Ym8 _ _ _ _ pre a Same(Reads pre Hist On Tick)).
- intros a b AtFinish Done E Cost(pre & Prefix & On & Time & Frame & Past)_ ep Epi TimeEp frames Storage.
exact(Yzy pre a dir _ Frame(Y21 _ _ _ _ _(Reads pre Past On Time))).
Qed.
End Head.
End Qa4G.

Module Qa54.
Import QvD QmO QoQ Qum Qi0.
Import Qaa7.
Import QbC QaA.
Import QaLx Qmk Qgj.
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


Import QvW QaKo QrF Qmk.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcc5 Qa4G QwV QwJ QwE QwG Qu5 QdZ.
Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes /\Yau x) /\Yce x.

Theorem YdJf input ctxt s0 k(head:state 64 HostMemory.HostMemory)high:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start high ->YB QG.entry_call start high ->
Yb3 start high ->code start=Yi ->reached QG.entry_call start driver head ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall x,reached driver head Ycc x ->Ybt x log) ->
YZ head bs tx msg fence first owns ->YiM head msg owns ->
(YmQ(YcY head) ->Yob head bs msg(YcY head)) ->
(forall child,YD head child ->Ybf head child msg) ->
(forall ev,YD head ev ->Ybh head ev 16=0) ->
mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->YmD owns head ->
(YqW start bs pl rows n bo arr tx log buf msg fence first(YcY head)) ->
YjL head high Live ->
Ya9 start pl ->Ygo start driver head ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len) ->
Live head ->YeO dir(w2n arr+128) (w2n tx)sel head ->Yf9 sel head ->
(forall p len,sel p len ->owns p len) ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->high<clock x ->
forall Inv,ordinary_storage_entry start head x bs pl rows n bo arr tx log buf dir msg fence first owns Inv.
Proof.
intros D start U P Seeds Cstart At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 Fuel Nib Under SubR Init Cover ClearSel Incl Sizes last Prefix On Tick Inv.
assert(Uy:YC QG.entry_call start(high))
by(intros p0 s1 f args b ls sh A B C E T G;exact(U p0 s1 f args b ls sh A B C E ltac:(lia)G)).
assert(Py:YB QG.entry_call start(high))
by(intros tag s1 sc fr A T B C;exact(P tag s1 sc fr A ltac:(lia)B C)).
assert(Balance:YzG bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns head(high)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(YPE input ctxt s0 k(high)bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a u op D Uy Py H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _(conj Code(YQ _ _ _ D):mapped start)At)as Mapped0.
assert(Handlers:YKp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)).
{ refine(YGv bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)Mapped0
(YGx bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D
(conj Code(YQ _ _ _ D))At eq_refl SubR H17 H8 H9
(YGw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)D
(conj Code(YQ _ _ _ D))At Uy Py
(YGu bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D
Under Uy Py Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(Ybvm bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns sel input ctxt s0 k head(high)
D Uy Py(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18(fun _=>H19)
Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Prior & Dispatch & Inputs & Restore).
 
destruct(YcH _ _ _ Uy Py)as(Uz & Pz).
assert(Keep:forall x,QbE.driver_prefix head x ->Yal Yap x=true ->high+1<=clock x ->
live_history Live head x /\ (Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation(w2n stop-w2n reservation) /\Yau x) /\Yce x).
{ intros x0 Px Ox Tx.
refine((YdJe bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns input ctxt s0 k head(high+1)
D Uz Pz(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _(fun _=>H19)
_ _ Nib Under SubR Init _ _ x0 Px Ox Tx)).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(YlB _ _ _ _ O)
Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(YlB _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr & St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(YlB _ _ _ _ O)La ep Epi ltac:(lia)). }
destruct(Keep last Prefix On ltac:(lia))as(H & L).
destruct(Prior last H On ltac:(lia))as((Bank & Pack & Target & Journal) & Store & _ & Read).
exact(conj(conj Bank(conj Pack(conj Target(fun Pr _=>Journal Pr L))))(conj Store(conj H11 Read))).
Qed.
End Head.
End Qa54.

Module Qauv.
Import QgD Qa1o.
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
Import SourceSemantics Parameters.
Import panLang.
Import QbT QY QaE Qcy Qdp QahZ QkL Qlr Qlv QcY QN Qaq Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaZd.
Lemma ordinary_target_seed {F}(s:state 64 F)bs msg(owns:word 64->N->Prop):
(forall ev,YD s ev ->Yj s ev 112=Word msg) ->
((exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\Yj s msg 32=Word ptr) \/
(exists key,Yj s msg 32=Word key /\aligned 3 key=true /\w2n msg+176<=w2n key /\Yb5 20 owns key)) ->
w2n msg+40<=scratchStart ->
owns(n2w 88:word 64)(w2n bs+80-88) ->
YiM s msg owns /\
(YmQ(YcY s) ->Yob s bs msg(YcY s)) /\
YmD owns s.
Proof.
intros Ptr[(key & Low & High & Name)|(key & Name & A & Beyond & Query)]Fit Area.
2:{ split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intro Root;exact(Yd1T(YcY s)bs msg Root Ptr(ex_intro _ key(conj Name(conj A Beyond)))).
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))). }
assert(Query:Yb5 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a(j & J & ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold YA;rewrite(Ynn key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intros(e & r & E & R & Tag)ev rec tail(X & Y & Ch).
rewrite E in X;injection X as <-;rewrite R in Y;injection Y as <-.
pose proof(Ylb _ e r _ Ch _(spill_root(YcY s)e r Tag))as Eq.
injection Eq as ->.
apply YaLv;split.
+ left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+ intros[|i pre]p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
Import Qaa7.
Import QbC QaA.
Import QaLx Qmk Qgj.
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


Import QvW QaKo QrF Qmk.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QwV QwJ QwE QwG Qu5 QdZ.
Import Qaya QZs QlT QdJ Qar Qtf Qgp QaJ0 QaAV Qadz Qady QmO.
Import Qa54 Qum QZC Qnw QaXe.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Definition ordinary_reservation_inputs(start s:S) :=
Yx0 s dir(w2n tx) /\Ybx s msg /\
Yau(YcY s) /\YI5 s dir /\
(forall ev,YD s ev ->Yj s ev 112=Word msg /\Ybf s ev msg /\Ybh s ev 16=0) /\
YepV s bs tx msg fence first /\
YqW start bs pl rows n bo arr tx log buf msg fence first(YcY s) /\
ordinary_range_roots start(lower+1) /\ordinary_range_debits start(lower+1).

Theorem reserved_active_heads input ctxt s0 k(s t:S)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->Ygo start driver s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->Yho start pl ->w2n(YE bs)+64<=w2n arr+128 ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
(forall x,reached driver s Ycc x ->Ybt x log) ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_reservation_inputs start s ->
exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) /\
GW start wide s /\
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct Init as(Limit & Warm & Links & Cache & Fields & Dest & Entry & Roots & Due).
destruct(Yarx s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(proj1 Live)Limit Warm(proj2(proj2(proj2(proj2 Bounds)))))as(hp & parts & records & zones & index & Hptr & Max & Frozen & Group & Span).
set(base:=fun b len=>owns b len \/ (Yea s hp dir parts records zones b len \/YV index b len)).
destruct(Yc5J s bs tx msg fence first base Group Dest)as(wide & Wide & Incl & TargetSeed).
assert(Cover:YeO dir(w2n arr+128) (w2n tx)wide s).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(Incl b len(or_intror Q))(Span b len Q)). }
assert(W:GW start wide s)by exact(conj(conj Wide(proj2(proj1 Live)))(proj2 Live)).
assert(Base:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)
by(intros b len R;apply Incl;left;exact(Protect b len R)).
pose proof Wide as(h & _ & _ & _ & _ & _ & Hi & BT & _ & _ & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bds).
change(w2n Yy)with scratchStart in Hi.
assert(Area:wide(n2w 88:word 64)(w2n bs+80-88)).
{ apply Base;left;left;left;right;right;right;right;right;split;reflexivity. }
destruct(ordinary_target_seed s bs msg wide(fun e E=>proj1(Fields e E))TargetSeed ltac:(lia)Area)
as(QueryW & Initial & Target).
assert(Stack:Yce(YcY s)).
{ destruct(proj1(proj1 Entry))as(ev & rec & tail & root & stack & (Start & _ & e & r & Act & C & Fr & Lo & Hi0 & _) & _).
pose proof Start as(A' & C' & _).
unfold YD in Act,A';rewrite Act in A';injection A' as <-.
rewrite C in C';injection C' as <-.
exists e,r;exact(conj Fr(conj Lo(conj Hi0 Start))). }
set(sel:=Yao6 s(w2n tx)wide).
pose proof(YatF s dir(w2n arr+128) (w2n tx)wide Cover Cache)as Selected.
assert(Sizes:forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx).
{ intros p len Z;destruct(Bds p len(proj1 Z))as(Lp & Sz & _).
exact(conj Lp(conj Sz(proj1(proj2 Z)))). }
exists wide;refine(conj(fun b len Own=>Incl b len(or_introl Own))(conj Base(conj W _))).
refine(ordinary_meter_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s0 k input ctxt s t rv
D M At U P Run Cut W _ Roots Due).
intros x H O T Fuel.
pose proof Bounds as(BL & LB & BA & AT & AF).
set(cut:=clock x-1).
assert(Le:lower<=cut)by(unfold cut;lia).
assert(Up:YC QG.entry_call start cut)
by(intros p y f args b ls sh C0 S0 A0 E B0;exact(U p y f args b ls sh C0 S0 A0 E ltac:(lia))).
assert(Sp:YB QG.entry_call start cut)
by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
refine(YdJf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide sel
input ctxt s0 k s cut D Up Sp(fun high Le0=>Seeds high ltac:(lia)) (proj1 M)At Digit Sponge Low ltac:(lia)ltac:(lia)
(fun b len R=>Base b len(or_introl R))Bound Bounds Journal Wide QueryW Initial
(fun e E=>proj1(proj2(Fields e E))) (fun e E=>proj2(proj2(Fields e E)))Map
(Base _ _(or_intror(conj eq_refl eq_refl)))Room Target Entry(Fuel _)Nib Out Base
(conj(conj(proj1 W)(Yb8(YcY s)s eq_refl Links))
(registered_stack_frame(YcY s)s eq_refl Stack))Selected
(Yalg s(w2n tx)wide) (fun b len R=>proj1 R)Sizes
x(YRY _ _ _ H)O ltac:(unfold cut;lia)_).
Qed.

Theorem ordinary_reserved_return input ctxt s0 k(s t:S)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->Ygo start driver s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->Yho start pl ->w2n(YE bs)+64<=w2n arr+128 ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
(forall x,reached driver s Ycc x ->Ybt x log) ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~Yy1 s ->~YzB s ->ordinary_reservation_inputs start s) ->
(forall wide:word 64->N->Prop,
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(~Yy1 s /\~YzB s))as[(A & B)|Skip].
2:{ refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(Protect _ _(or_intror(conj eq_refl eq_refl)))Room s t rv Map Live _ Run Cut).
intros A B;exact(False_rect _(Skip(conj A B))). }
destruct(reserved_active_heads input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut(Init A B))
as(wide & _ & Base & W & Heads).
refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Base _ _(or_intror(conj eq_refl eq_refl)))Room s t rv Map W _ Run Cut).
intros _ _;exact(Sites wide Base Heads).
Qed.
End Driver.
End Qauv.

Module QbUs.
Import QOH.
Import Qih Q4t QpP.
Import QSw QmN.
Import QaR Qdp.
Import QavA QaKj QbdD Qac QdI QIr QaD Qa0i Q8O QbrZ.
Import Qbbb QW1 QamX QRV QajW Qag.
Import panLang.
Import Qa9T QbeV.
Import QMJ QZ QY.
Import string.
Import mlstring.
Import QU.
Import QrE Qa3h.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaH5 QaW QA5 QbK Qau QafO QY4 QQ5 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import panProps.

Import QBS QakR Qaj Qh5.
Import QMq QSY QbgI.
Import QCk.
 
Theorem deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop) (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len /\YA b len a) ->
forall en mid val packet stop,let owns:=Yag base packet stop in
Y0W en bs tx msg fence first owns ->YuE en tx fence ->
Ybt en log ->Yavn en msg fence ->Yj en msg 24=Word(n2w 0) ->
Yyg en msg ->YMo en bs tx msg fence first ->
wrapper_packet_origin start lower(Yh guestFn_account_deployable)en msg packet ->
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
YCG mid bs tx log msg fence first owns /\
(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Low Included Covered en mid val packet stop owns(KeyRegion & Target)InitialStorage InitialNames Env Zero Loc SenderSeed Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct KeyRegion as(key & previous & Addr & Gr0 & Q0).
destruct(YaRA en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)
as(extra & sender & Gr & Operand & SenderCell & SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YO6 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YO6 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(YaNL en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:YuE mid tx fence /\Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _(ex_intro _ key(conj Addr Operand))_(conj Gr(proj2 Init))InitialStorage).
{ intros b len[B|B];left;[left;now apply Included|now right]. }
split.
{ apply(YcN0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen(path_mapped _ _ _ _ M Root)).
- intros b len[B|B];left;[left;now apply Included|now right].
- intros a[W|Fields].
+ destruct(Covered a W)as(b & len & R & C);exists b,len;split;[left;now left|exact C].
+ exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold YA;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(YjH x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
* apply(YC4 x z a v C);[|exact Ev].
apply(YDn input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Broad as(AfterStorage & (Final & Cat) & Keep);split;[|intros a W;exact(Keep a(or_introl W))];split.
2:{ split;[|split;[apply(YbF4 en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(YKz en mid msg(Keep _(or_intror(or_introl eq_refl)))Loc)|];exists sender,wide;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(YbW3(Yh guestFn_account_deployable)en mid _ log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold Yj;rewrite(Keep _(or_intror(or_introl eq_refl)));exact(Target key Addr).
Qed.
End QbUs.

Module QaX9.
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


Import QcH QlV QjB QeW QaG QaR.

Import Qos Qah Qa2 QU Ql8 ProtectedGlobal QalP QQ QY QdL Qan.
Import pan_commonProps.


Import Qaf8 QEJ QatL.
Import list.


Import QaHc Qaua Qbf QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qtf Qno Q98 Q3v QaA Qas QcP QbC Qbo QgK QaD.


Import Qv3.
Import QMb Qao Qag Qae.
Section Cache.
Variables(start:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Lemma exit_heap(s:S):P s ->exists h,Yo s h /\alignment.aligned 3 h /\w2n h<=w2n Yy.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & h & _ & _ & _ & H & A & L & _).
exists h;auto.
Qed.

Lemma exit_transfer(s t:S)hp: mapped s ->table_heap_frame s t hp hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Proof.
intros _ Frame W(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Tables as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(live_placed_at_open s t bs hp hp w q Frame ltac:(lia)W L Placed)as(NewQ & PQ).
exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(YsX s t bs tx msg fence first _ hp hp Tables Frame)))))))).
Qed.

Lemma exit_move(s t:S):mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Proof.
intros M E D B Live;destruct(exit_heap s Live)as(h & H & A & L).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
refine(exit_transfer s t h M _ _ Live);[constructor|now rewrite Gl].
all:try assumption;try now rewrite Gl.
- unfold Yo;now rewrite Gl.
- exact(conj(N.le_refl _)L).
- intros;now rewrite Mem.
Qed.

Lemma exit_ev(s:S)val:mapped s ->P s ->P(set_global(strlit "ev")val s).
Proof.
intros M Live;destruct(exit_heap s Live)as(h & H & A & L).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")val s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(exit_transfer s _ h M);[|apply Names;discriminate|exact Live].
constructor;[exact H|unfold Yo;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)L)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
End Cache.
End QaX9.

Module QcM6.
Import QY Qiu.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaFI QrE QajW QaCp QA9 QaM QjN QcQ Qdy QDD Qft QanS Qde QMe Qd1 Qbv Qag Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbr QCx QaV Qap QbK Qad Qae Qbo QN QT QU Qam QaW QbD QpH QqR Qbt Qat QaQ.
Open Scope N_scope.

Import HostMemory.
Import QaX9 Qtf QaE Qan3 QbXR Qah Qig Qqa QOE QZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_create_finish).
Local Opaque evaluate Yi guestAst.
Section Deposit.
Variables(start s:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun x=>process_cache_exit start x bs arr tx msg fence first packet).
Local Abbreviation ws:=(fun x:S=>FLOOKUP(globals x)(strlit "ws")).

 
















End Deposit.
End QcM6.

Module Qbbg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QaGv QaE Qap QZ QFo QcU QaR Qbo Qad QJ Qaf Qab Qaa QQ QG QT QN QbL QtS Qd7 Qam QaV Qel Qa2 Qah ProtectedGlobal Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import HostMemory.
Import Qa8o Qno Qtf QMb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yh2S {F}(s t:state 64 F)f args p ls rt r:
mapped s ->YbEW f ->QJ.entry_call s f args p ls rt ->
let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Names Enter en Run.
refine(YbD _ _(Ybw _ 4)p _ en t _(proj1 M)Run).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai s(strlit "refill_frame_state_gas")vs[]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
pose proof(Yai s(strlit "frame_halt")vs[(strlit "err",One)]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
Qed.
End Qbbg.
