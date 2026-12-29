From Candidate Require Import ProofBatch0057 ProofBatch0006 ProofBatch0000 ProofBatch0058 ProofBatch0122 ProofBatch0121 ProofBatch0067 ProofBatch0014 ProofBatch0002 ProofBatch0007 ProofBatch0022 ProofBatch0092 ProofBatch0089 ProofBatch0046 ProofBatch0039 ProofBatch0025 ProofBatch0035 ProofBatch0018 ProofBatch0054 ProofBatch0081 ProofBatch0123 ProofBatch0003 ProofBatch0032 ProofBatch0131 ProofBatch0047 ProofBatch0085 ProofBatch0011 ProofBatch0036 ProofBatch0120 ProofBatch0124 ProofBatch0024 ProofBatch0001 ProofBatch0045 ProofBatch0004 ProofBatch0062 ProofBatch0013 ProofBatch0076 ProofBatch0093 ProofBatch0100 ProofBatch0104 ProofBatch0077 ProofBatch0069 ProofBatch0023 ProofBatch0082 ProofBatch0021 ProofBatch0066 ProofBatch0084 ProofBatch0129 ProofBatch0114 ProofBatch0127 ProofBatch0126 ProofBatch0125 ProofBatch0040 ProofBatch0086 ProofBatch0034 ProofBatch0096 ProofBatch0111 ProofBatch0090 ProofBatch0056 ProofBatch0063 ProofBatch0128 ProofBatch0095 ProofBatch0098 ProofBatch0070 ProofBatch0012 ProofBatch0097 ProofBatch0083 ProofBatch0087 ProofBatch0088 ProofBatch0102 ProofBatch0080 ProofBatch0065 ProofBatch0055 ProofBatch0053 ProofBatch0078 ProofBatch0044 ProofBatch0099 ProofBatch0064 ProofBatch0049 ProofBatch0103 ProofBatch0026 ProofBatch0009 ProofBatch0075 ProofBatch0060 ProofBatch0109 ProofBatch0094 ProofBatch0059 ProofBatch0038 ProofBatch0072 ProofBatch0043 ProofBatch0051 ProofBatch0113 ProofBatch0020 ProofBatch0061 ProofBatch0010 ProofBatch0029 ProofBatch0037 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0052 ProofBatch0041 ProofBatch0074 ProofBatch0071 ProofBatch0005 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0068 ProofBatch0118 ProofBatch0115 ProofBatch0105 ProofBatch0091 ProofBatch0106 ProofBatch0073 ProofBatch0019 ProofBatch0130 ProofBatch0101 ProofBatch0119 ProofBatch0116 ProofBatch0117 ProofBatch0079.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qccb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb8 QY QT Qpa Q8U QPy QaJ QZ Qap QbU QVe Qrk QRo Qsz QQ QjE Qai Qao QJ Qbw Qac Qk5 QaI QN QG QAh QEw QiE QcNu Qav QaS Qae Qag Qfb QccT Qcca Qcbe QcPE Qaz Qb3 Qxe Qad Qf5.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QpW QaU QcOF QS8 QaR QcPF QcPG QcP6 Qab QbM Qaj QcNL QcM6 QbT Qbm Qd8 Qaa.

Lemma history_quiet_dispatch watch input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
w2n(YE bs)+64<=w2n watch ->
read_watch a bs tx msg fence first watch a ->memory u watch=memory a watch.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above Init.
pose proof Init as(_&owns&R&Tr).
pose proof Tr as(Min&_).
pose proof R as(hp&_&_&_&Ptr&_&Max&_).
pose proof(tracked_below a bs tx msg fence first owns hp watch R Ptr Tr)as End.
assert(Below:w2n watch+8<=scratchStart)by(change(w2n hp<=scratchStart)in Max;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(Ya0 a(n2w op)) ->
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
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Loc:YQD ev watch 0)by(right;now rewrite(proj1 WORD_ADD_0)).
assert(Handler:forall h y r,reached YA a(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(r,y) ->
Yaf r ->memory y watch=memory a watch).
{ intros h y r At Eq Run Flow.
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy a)as MG.
pose proof(Yer a h ev rec MG Ex)as Sh.
pose proof(Yen a h ev MG Pb)as Bh.
assert(Ah:Y8 h)by(unfold Y8,YaL in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena).
assert(Keep:Yj y watch 0=Yj h watch 0).
{ refine(YiFI watch 0 start h y _ ev rec r Kind(proj1 M)Root Mh Fr Gap Loc _ Sh Bh Ah Run Flow _).
- intros pre rr Pre Good;split.
+exact(Yfyt start h pre h _ ev rec rr Kind(proj1 M)Root Mh Fr Gap
(WWcb h _ Kind At Root Eq) (conj(conj Sh(fun _ _=>eq_refl))(conj Bh Ah))Pre Good).
+unfold Yj;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a).
exact(proj1(quiet_setup_watch watch input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Below Above Init h At Eq pre rr Pre Good)).
- intros en mid flag Inner Live Quiet Generic Good.
pose proof(Yn _ _ _ _ _ _ At Inner)as Hit.
pose proof(path_mapped _ _ _ _ Ma Hit)as Me.
apply(YiEz watch 0 en mid h ev rec flag Me Fr Loc Gap Live Generic Good).
intros ->.
destruct(generic_publication_records input ctxt s0 k lower en mid ev rec D
(Yn _ _ _ _ _ _ Site Hit)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Body Generic))Generic)
as(_&child&cr&cm&_&_&_&_&_&_&_&Words&_).
unfold Yj;rewrite(proj1 WORD_ADD_0).
exact(Words Quiet a(proj1 Ma)Site(ex_intro _ _(ex_intro _ h(conj Kind(conj At Inner))))
bs tx msg fence first owns R watch Min(ex_intro _ hp(conj Ptr(conj End Max)))). }
unfold Yj in Keep;now rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a)in Keep. }
refine(YijS op a u ev rec lower watch _ Fa Ma Fr Gap(YcD a ev rec Ex)Below Body Low _ _).
- destruct Lop as[->| ->];cbn[List.In];auto 8.
- intros h y r At Eq Run _;exact(Handler h y _ At Eq Run Logic.I).
- intros h y exn At Eq Run _.
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy a)as MG.
assert(Ah:Y8 h)by(unfold Y8,YaL in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena).
destruct(Yfyz start h y _ ev rec exn Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)Fr Gap
(WWcb h _ Kind At Root Eq) (Yer a h ev rec MG Ex)(Yen a h ev MG Pb)Ah Run)
as((((Ev&Cur&Empty&_) &_) &_) &_).
exact(conj Ev(conj Cur(conj Empty(Handler h y _ At Eq Run eq_refl)))).
Qed.
End Qccb.

Module Qccc.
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
Import QaA Qgd Qto Qef Qfn Qar QdC QdV Qb3 Qet Qbe QbY QaF QbM QwN Qa4 QaL QbP QjZ Qkz Qai Qcu QqG Qcg QJ Qac Qag Qm7 QfT QccQ QccR QlD Qmq Qjf Qiv Q0o QlZ Qmh Qie Qia Qj1 QkC QcJ QiI Qaa QN Qaq Qas QG Qaz Qad QnI Qct Qae Qe7 QoH QaJ QQ Qxh Quq Qus Qau Qaj Qccb Qab Qba.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_paid_creation_words(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),YwL L s a b lower ->
reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(YA,a)=(None,b) ->
lower<clock b ->YdD L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16) ->
Yy a<>Yy s ->Keep a b.

Theorem history_quiet_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
history_paid_creation_words head lower ->
history_launch_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold YnS in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YCf a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyG start a lower M(Qau.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia)_).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End Qccc.

Module Qccd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qc1F QbNb Qef QY Qnk Qan QaF QbM QgL QG8 Q0U Q7X QZs QcPN QcOc Qnx QaI Qxg QKx QPx QxQ Qb8 QT Qpa QU QPy Qb3 QaJ Qap QAX Qf5 QaU Qrk Qsz QQ Qab QcM9 QVp Qai Qao QJ Qac Qag Qaa QN QG Qam QPu QiE Qav Q9W QccW Q9q Qcbe Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma receipt_lookup_packet_watch(o:S)watch input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
w2n YG<=w2n bs ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
(YiDh x bs tx key \/Yd5 x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg(Old&X&Rx&Track).
pose proof(proj1(YiYO(fun _ _=>False)input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key
D U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg X Rx))as Rz.
split;[|exists X;exact(conj Rz Track)].
refine(eq_trans _ Old).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yim x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(watch_frame o bs tx msg fence first watch x en eq_refl(conj Old(ex_intro _ X(conj Rx Track))))as(_&Y&Ry&Ty).
destruct Query as[Query|K].
2:{ exact(history_lookup_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key(YCC x en _ _ _ K eq_refl eq_refl eq_refl)Arg Ien Y Ry watch Ty). }
assert(Q:YiDh en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YnC x en _ _ _ _ eq_refl Tx)(YnC x en _ _ _ _ eq_refl Bl)). }
exact(history_getter_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien Y Ry watch Ty).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhN(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.

Lemma sender_lookup_packet_watch(o:S)watch input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
w2n YG<=w2n bs ->
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->
reached(YeA op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
YdR x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm/\ Yg0D ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5X op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(receipt_lookup_packet_watch o watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix
(or_introl(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.

Lemma paid_sender_site_packet_watch(o:S)watch input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
sender_site site=true ->YN site(strlit "get_account")args ->
forall x p ls rt r z,reached(YeA op)e site x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi7w input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YrZ a u e x z YbX _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(sender_lookup_packet_watch o watch input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YKf op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a x addr Reg Key)).
Qed.
Lemma paid_nested_packet_watch(o:S)watch input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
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
QJ.entry_call v(strlit "get_account")args b l ty ->
forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yaf res ->
read_watch o bs tx msg fence first watch v ->read_watch o bs tx msg fence first watch fin.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(YrZ a u e v fin YbX _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:Yi6m site=true).
{ unfold Yi6m;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi6x _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.

assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(Y2S input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)
as(key&_&_&Ien&Addr&Target).
set(en:=set_locals ls(dec_clock x))in*.
refine(receipt_lookup_packet_watch o watch input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved(Yn _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End Qccd.

Module Qcce.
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
Import Qjl Qbg Qc1H Qc1O Qc1B QNC QU Qan Qaj QgL Q3s Qxg QKx Qef QPx QxQ Qb8 QT Qpa Qkd Qnk QPy Qb3 QaJ QZ Qap QbU QAX Qf5 QbM QaU Quo Qrk QpW Qsz QQ QbT QjE Qab Q7W Q0U Qai Qaf Qao QJ Qac Qag QcXJ QcXK Q9W Qaa QaI QN QG Qam QPu QiE Qav Qae Qcbr Qcbe Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_alive_read(o:S)watch input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->w2n YG<=w2n bs ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->
w2n watch+8<=scratchStart ->read_watch o bs tx msg fence first watch en ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start Visit U P Time Sponge Ix Addr Mode Run Below Old.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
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
assert(At:reached QG.entry_call start(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfZ x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
destruct(watch_frame o bs tx msg fence first watch en x eq_refl Old)as(Eq&X&Rx&Track).
destruct(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D At U P B(N.le_trans _ _ _ Time Ck)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)X Rx)as(Next&Keep).
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(watch_frame o bs tx msg fence first watch last _ _ _);[reflexivity|].
refine(watch_operand o bs tx msg fence first watch y last Below _ _).
- refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
- split;[exact(eq_trans(Keep watch Track)Eq)|exists X;exact(conj Next Track)].
Qed.

Lemma paid_alive_watch(o:S)watch input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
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
forall x p ls rt res fin,reached(YeA 241)e site x ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->
w2n watch+8<=scratchStart ->read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch fin.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl.
destruct(YrZ a u e x fin YbX _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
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
pose proof(Yfo z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YV1 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
intros Below Old.
exact(history_alive_read o watch input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D(Yn _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run Below
(watch_frame o bs tx msg fence first watch x inner eq_refl Old)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End Qcce.

Module Qccf.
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

Import Qxg QxQ Qb8 QT Qb3 QaJ Qap QbU QAX Qf5 QbM Qaj QaU Qrk Qsz QQ QjE Qab Q0U QVp Qai Qao QJ Qac Qag Qcbe QccX QccV QccZ Q9C Qaa QaI QN QG Qaz QPu QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma paid_setup_read_watch watch input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
w2n(YE bs)+64<=w2n watch ->
forall h,reached YA a(Yh(Yaz op))h ->Yl h=Yl a ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
forall x p ls rt out z,reached(YeA op)h site x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->Yaf out ->
read_watch a bs tx msg fence first watch x ->read_watch a bs tx msg fence first watch z.
Proof.
intros D start U P Site Body Low Lop Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above h Hit Eq site f args W Ne Here x p ls rt out z At Enter Eval Good Lx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(YQM input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Ylg h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiZW a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Lop eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as(Setup&Key).
exact(launch_warm_watch a x z watch ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt out
(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Lx). }
destruct(YQq f W Ne Nw)as[->| ->].
2:{ exact(launch_delegation_watch a watch YbX input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low(or_intror(conj Lop(conj eq_refl eq_refl)))Mh Eq Fr Gap Ex Arena Lay Links W1 W2
site x args p ls rt out z At Here Enter Eval Good Above Lx). }
destruct(YrZ a u h x z YbX _ site _ args p ls rt out lower Hit Body Low At Here Enter Eval)as(Lz&Rp).
refine(external_site_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt out
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Mh At)Enter Eval Good _ Above Lx).
refine(Y2S input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "ext_code_of")args p ls rt
D U P Lop Mh Fr Floor Order J Cbk Root At _(or_introl eq_refl)Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia.
Qed.
End Qccf.

Module Qccg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP Q3s QCx Qxg QbXp Qc1E Qc1B Qbb8 QKx Qef QNC QSF QxQ Qb8 QT Qkd Qax Qb3 QaJ Qap QbU QAX Qf5 QbM QgF Qbq Qrk QpW QQ QjE Qab Q0U Q7g Qai Qao QJ Qac Qag QcXL QcXM QcXN QcOw QcR1 Qaa QaI QN QG Qd8 QPu QiE Qav Qa6 Qccd Qcce Qccf Qcbe QccU Qaz QPx.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma paid_setup_watch watch input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
w2n watch+8<=scratchStart ->w2n(YE bs)+64<=w2n watch ->
read_watch a bs tx msg fence first watch a ->
forall pre r,evaluate(YeA op,e)=(r,pre) ->YaW r ->
read_watch a bs tx msg fence first watch pre.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Below Above Init pre r Run Flow.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(Yn _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yl e=Yl a)by exact Fe.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
set(Layout:=fun y=>read_watch a bs tx msg fence first watch y).
assert(MG:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 e).
{ unfold Y8,YaL in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,QkP.YeP a y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(Yj9 a ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
set(q:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec q).
{ refine(conj K(conj Unt(conj Lev _)));unfold q;split;intro EqAddr;apply Qa6.Ydn in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }

assert(Shift:forall x z,Yo2 x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(watch_operand a bs tx msg fence first watch x z Below(proj1 D0)Lx). }
refine(proj2(proj1(YgSQ a ev ev ev ev ev ev rec q Fr Gap Cls Hand
Layout Shift e pre _ r Kind Me _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:Y8f a ev rec q z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgI YbX _ _ _ _ _ _ _ _ SiteE At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YiJt start x z a site' ev rec args p ls rt out q CodeStart Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
destruct Lx as(Prev&O&R&Tr).
split.
+exact(eq_trans(launch_expand_low watch start x z ev rec site' args p ls rt out
CodeStart Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good Below)Prev).
+exists O;exact(conj(proj1(YhQ2 O start x z ev rec site' args p ls rt out bs tx msg fence first
CodeStart Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good O R))Tr).
- assert(Wm:Ydr YhW name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaT _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
split.
+destruct(YiEH x ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here
(or_introl(conj eq_refl eq_refl))x p ls rt out z At(conj Ix eq_refl)Enter Eval Good)as(((Sz&_) &Bz&Az) &Slot).
destruct(Yj9 z ev rec 112 Fr Gap Sz eq_refl)as(_&_&_&_&_&Apart&_).
exact(conj(conj Sz(conj Apart(eq_trans Slot(proj2(proj2 Watch)))))(conj Bz Az)).
+destruct Wm as[Wr|[->|[-> ->]]].
*exact(paid_setup_read_watch watch input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above e Rl Fe site name args Wr Ne Here x p ls rt out z At Enter Eval Good Lx).
*destruct(sender_site site)eqn:Yes.
-- exact(paid_sender_site_packet_watch a watch input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt out z At Enter Eval Good Lx).
-- exact(paid_nested_packet_watch a watch input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At Enter out z Eval Good Lx).
*exact(paid_alive_watch a watch input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here x p ls rt out z At Enter Eval Good Below Lx). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))
(watch_frame a bs tx msg fence first watch a e Eq Init))
(conj(Yen a e ev MG Pb)Ah)).
Qed.
End Qccg.

Module Qcch.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QEh QeC Qhh QDX QPG Qb6 QKq QgZ QeE Qar QY QT Qah Qau QcR QaJ Qap Qbh QaT QaF Qaj Qa9 Qm5 QaC QxE Qca Qbk QaU QQ QbT Qa8 Qab Qai Qbn Qc8 QdW QdG QzM Qaf Qao Qs5 QJ Qcd QhH Qvu QN8 Qaa QaR QN Qaq QdF QG Qaz Qby QmE QJk.
Open Scope N_scope.
Import QmR Qk6 Qas QccH QB2 Qef.
Local Abbreviation move:= (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.

Theorem history_switch_word(X:word 64->N->Prop)base len watch builder input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start prologue en ->
Y7 en bs tx anchor fence first X ->X base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n watch+8<=w2n anchor+176 ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Ycb en bs tx anchor fence first sender) ->
(YcL bs recipient \/Ycb en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Y7 t bs tx anchor fence first X/\memory t watch=memory s watch.
Proof.
intros D start U P Pro RX Region Cell LogEnd EndWatch Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good QeC.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCd input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YHN input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAH start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlF;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yak _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite(proj2(Yak _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPG.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y7U en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Ycf en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcF s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuP en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb6 en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
destruct(history_transfer_word_region X base len watch input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient
D At(Preserve X RX)Region Cell LogEnd ltac:(lia) (or_intror EndWatch)Initial U P Run Time Sponge Sender Recipient
(YgK en m _ _ _ _ _ sender Preserve SR)
(YgK en m _ _ _ _ _ recipient Preserve RR)
Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))
as(_&Own&Word).
exact(conj(Own X(Preserve X RX))Word).
Qed.
End Qcch.

Module Qcci.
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



Import QbVu QPp QeE QY Qu4 Qa9 Qm5 QoA QmS Qkl QaW Qbe7 Qbe8 Qb6 Qai Qbh QbWR QbWT Qa3 QwZ Qy0 Qbp Qe8 QbeC QbeD QRx QgI Qcv Qcs Qau QfQ Qc8 Qvp QbmR QbeB Qe2 Qci QcR Qjt QjU Qaj Qab QdW Qj4 QwJ Q48 Qaf Qao Qbw Qag QX7 Qaa QG QkT QxJ Qbk0 Qbk1 QaC Qbe9 QbeE QFa QI0 QbeA Qblj Qar QT Qah QeZ Qd3 Qf4 Qce QZ QbF Qap QaF QbI QaU QQ QdG QJ Qac QN QdF QbAB QlL Qxi Qgy Qae QCe Qaq Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).


Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).

Context(watch:word 64).
Hypothesis WatchLow:w2n bs<=w2n watch.
Hypothesis WatchHigh:w2n watch+8<=w2n msg+176.
Local Abbreviation Both:=(fun x:S=>Ready x/\memory x watch=memory pre watch).
Lemma history_paid_growth(x y:S)hp stop:
Both x ->table_heap_frame x y hp stop ->Both y.
Proof.
intros(R&K)H;split;[exact(Ygh2 pre bs pl rows n bo arr tx log builder msg fence first x y hp stop R H)|].
pose proof(proj1(proj1 R))as(h&_&_&_&Ptr&_&_&_&TF&FM&Top&FH&_).
pose proof(table_heap_before _ _ _ _ H)as Eq.
unfold Yo in Ptr,Eq;rewrite Ptr in Eq;injection Eq as<-.
exact(eq_trans(table_older_words _ _ _ _ H watch ltac:(lia))K).
Qed.
Lemma history_paid_emit input ctxt s0 k(x y:S)child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YH child ->YF x child ->scratchStart<=w2n floor ->YgM x child floor ->
Both x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Both y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOV x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(history_paid_growth x y hp top Init _).
constructor;first[assumption|idtac].
- exact(YbG _ _(Ybx(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbG _ _(Ybx(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a Low.
refine(YYS input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
Lemma history_paid_dispatch input ctxt s0 k(p:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->
sourceBase<=w2n bs ->
forall site args,YN site(strlit "run_precompile")args ->
YcE prologue p Both site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yg8)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(YghB pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x _ ls rt r y At(proj1 Init)Enter Run Flow)as Post.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
split;[exact Post|].
exact(eq_trans(YghA input ctxt s0 k p en child bs hp watch r y D Root Visit A Fr Bs Ptr Lim WatchLow ltac:(lia)Run Flow)(proj2 Init)).
Qed.
Lemma history_paid_data(x y:S):
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygh7 pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- exact(eq_trans(f_equal(fun m=>fst m watch)E)Old).
Qed.
Lemma history_paid_prologue input ctxt s0 k(p z:S)child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YF p child ->YH child ->scratchStart<=w2n floor ->YgM p child floor ->
(forall w,w2n floor<w2n w ->Ywz p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Both s ->Both t) ->
(forall site args,YN site(strlit "run_precompile")args ->
YcE prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
assert(Check:Yef YGb prologue=true)by(vm_compute;reflexivity).
refine(Yup prologue p Both history_paid_data YGb _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y3g f Name)as[->|[->| ->]].
- intros x b ls rt v y At Was Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good Was).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:YgM x child floor).
{ apply(Ytv p x child floor Fr Fresh).
intros w Later.
refine(YWB input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcF x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

exact(history_paid_emit input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M
(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F(history_paid_data x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)Body).
Qed.
Lemma history_paid_both_frame(x y:S):Yl y=Yl x ->Both x ->Both y.
Proof.
intros E(R&W);split.
- exact(YOD pre bs pl rows n bo arr tx log builder msg fence first x y E R).
- exact(eq_trans(f_equal(fun u=>memory u watch)E)W).
Qed.
Lemma history_paid_scratch(x y:S)ev rec:
Both x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YdA8 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,YeC ev rec a ->memory y a=memory x a) ->Both y.
Proof.
intros(R&Old)Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&MF&FH&_).
pose proof(Ygh4 pre bs pl rows n bo arr tx log builder msg fence first x y ev rec R Fr Lo Gap Dom Byte Keys Keep)as Post.
split;[exact Post|].
transitivity(memory x watch);[|exact Old].
assert(Bound:w2n watch+8<=w2n hp)by lia.
apply Keep;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
change(w2n Yz)with scratchStart in Lim;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
rewrite Eq,Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;rewrite Eq,Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma history_paid_start(s t:S)ev rec ret:
mapped s ->Ybh s ->YF s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->Both z) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Both t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YS2 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Both before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(history_paid_both_frame z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yhs handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhL z(strlit "evm_empty")).
refine(Ytf _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKF st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(history_paid_both_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(history_paid_scratch st u ev rec(history_paid_both_frame z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(history_paid_both_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YJD _ _ _ _ R Tail)as(G&W).
refine(history_paid_scratch before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qcci.

Module Qccj.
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
Import QPq QbeE QbeB QbeA QbfN QbfM Qjt QZ Qbh QbI QaV QbfT Qc1U Qc1V QCe QKx QNP QFa QB2 QPp Qc1W QI0 QM1 Qb6 Qar QY QT QaJ Qap QaF Qaj QaU QQ Qab Qai QdG Qao QJ Qcd Qac Qag QRC QhH QoA Qaa QaR QN QdF QG Qkl Qc1X Qcch Qcci QaC Qaq Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).


Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).



Lemma history_paid_packet(X:word 64->N->Prop)base len watch input ctxt s0 k lower(en t:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybn en ->
Yy en=Yy pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybn,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YX4 pre en bs tx msg fence first ->YhQU en t ->
Y7 pre bs tx msg fence first X ->X base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
memory t watch=memory en watch.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&
Ptr&Mode&Args&Keys&Older)Owners Region Cell LogEnd WL WH.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
enough(Out:Ready final/\memory final watch=memory pre watch).
{ rewrite(f_equal fst End:memory t=memory final),(f_equal fst Data:memory en=memory pre).
exact(proj2 Out). }
refine(history_paid_start pre bs pl rows n bo arr tx log builder msg fence first watch WL WH entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaO _ _ _ _ Pro))as TimeP.
destruct(Ygk7 pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
assert(Word:memory p watch=memory pre watch).
{ destruct(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&BT&TF&FM&Top&FH&_).
change(w2n Yz)with scratchStart in Lim.
rewrite(f_equal memory E:memory p=memory entry),Older by lia.
now rewrite(f_equal fst Data:memory en=memory pre). }
refine(history_paid_prologue pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed Word)Body Flow TimeP _
(history_paid_dispatch pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k p child D Visit A Fr Low)).
- change(YgM(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YZM input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good Prev.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
destruct(Ygk5 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
Me Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J)
as(H&Te&Je&sender&recipient&From&To&K1&K2).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
refine(eq_trans _(proj2 Prev)).
exact(proj2(history_switch_word X base len watch builder input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Visit(proj1(proj2 Seed)X Owners)Region Cell LogEnd WH Body TimeP A Fr(eq_trans(Cells _ _)Ptr)
(proj1 Seed)ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgK entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)K1)
(YgK entry p _ _ _ _ _ recipient(Ya1 entry p _ _ _ _ _ E)K2)
site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End Qccj.

Module Qcck.
Import Qbh Qab QbT QaF Qkl Qc1X QM1 QbfC QdF QcNL QcXP Qaa QaV Qag QKx Qao.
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

Import HostMemory.
Import Q7r QbfK QxQ Qap QaU QpW QaN Qag QcXO QcOF Qkm Qaq Qae Qxg QbfC Qef Qka Qb8 QY QT Qb3 Qet QaJ QcNL QaF Qf5 QbM Qbq Qrk QQ QbT QbP Qbm Qab QcO0 Qai QJ Qac QcQv QcXH QcXI QcXR QcP7 QcOw Qwn QcQx QcQw QOO QeN Qaa QaI QN QdF QG QiE Qav QcP8 Qccg Qccj Qcbe QaR QaC Qaz Qan Qaj.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma history_paid_dispatch_word(owns:word 64->N->Prop)b len q input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall pre,evaluate(YeA op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
Y7 a bs tx msg fence first owns ->owns b len ->YB b len q ->
w2n log+YJ<=w2n b ->w2n(YE bs)+64<=w2n b ->w2n q+8<=w2n msg+176 ->
memory u q=memory a q.
Proof.
intros D start U P Site Body Low Op Fetch Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields R Own InQ JL BL WH.
assert(Base0:sourceBase<=w2n YG)by(vm_compute;discriminate).
pose proof(N.le_trans _ _ _ Base0(proj1 Lay))as Base.
pose proof InQ as(Lo&Hi).
pose proof RM as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
change(w2n Yz)with scratchStart in Lim.
pose proof(proj1(proj1(proj2 Lay)))as KeyFloor.
assert(WL:w2n bs<=w2n q)by lia.
assert(Below:w2n q+8<=scratchStart)by lia.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached YA a(Yh(Yaz op))e ->
Yl e=Yl a ->QcO0.paid_ready e(Yaz op)).
{ intros e Rl Fe pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAY _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YiEL input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables&Journal&Key).
exact(YX3 e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
enough(Keep:Yj u q 0=Yj a q 0)by(unfold Yj in Keep;now rewrite(proj1 WORD_ADD_0)in Keep).
refine(YiF2 q 0 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fetch Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Ready _ _ _).
- right;now rewrite(proj1 WORD_ADD_0).
- intros e Rl Fe pre rr Pre Good.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
split;[exact(proj1(YiEJ input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Good))|].
unfold Yj;rewrite(proj1 WORD_ADD_0).
refine(proj1(paid_setup_watch q input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Below ltac:(lia)_ pre rr Pre Good)).
split;[reflexivity|exists owns;split;[exact R|split;[exact WL|exists b,len;auto]]].
- intros e Rl Fe en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
unfold Yj;rewrite(proj1 WORD_ADD_0).
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAY _ _ _ _ _ Path)as(w&RunW&L).
unfold YeA in Pre;rewrite Pre in RunW;injection RunW as<-;lia. }
destruct(YiEL input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Pre Time)as(Tables&Journal&Key).
pose proof(YXM e pre v en ev _ tgt bs tx msg fence first Kind Me Fr Ev Path E1 Addr Key)as Keys.
pose proof(path_mapped _ _ _ _ Me Hit)as Men.
pose proof(Yn _ _ _ _ _ _ Rl Hit)as At.
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Call))as TimeEnd.
pose proof(proj1(generic_publication_packet input ctxt s0 k lower en mid ev rec D Root Men(proj2(proj2 Bank))
Fr Gap(proj1(proj1 Bank))(or_intror Rows)U P TimeEnd Call)Rows)as Entry.
destruct(evaluate_invariants _ _ _ _ Pre)as(Dp&_&Bp&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Me)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Hit)).
pose proof(eq_trans E2(eq_sym E1))as Same.
pose proof(proj1(YiYW(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre None Pre Logic.I owns R))as Rp.
refine(history_paid_packet pre bs pl rows n bo arr tx log builder msg fence first owns b len q input ctxt s0 k lower en mid
D U P Root Same De Be _ Base Tables Journal Keys Entry Rp Own InQ JL WL WH).
unfold Ybn;rewrite Call;exact TimeEnd.
Qed.
End Qcck.

Module Qccl.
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
Import Qgd Quq Qxg QfY Qef Qdg Qar QT QdC Qus QdV Qau Qb3 QaJ QaX Qbe Qap QbY QaF Qf5 QbM Qaj QoH Qa4 QQ QaL QbP Qjo Qkz Qai QaE Qcu Qcg QJ Qac Qag QfT Qxh Qcck Qccc QlD Qmq Qjf Qiv Qe4 Qmh QdD Qj1 QkC QcJ QiI Qaa QN Qaq QjM QdF Qas QG Qat Qba Qaz Qad QnI Qct Qav Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma YijT(start head a b:state 64 HostMemory.HostMemory)Live lower(op:word 8):
reached QG.entry_call start driver head ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower+1<=clock x ->YbR start x) ->
YBk start(lower+1) ->
YwL Live head a b lower ->
reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->(w2n op=241 \/w2n op=242) ->evaluate(YA,a)=(None,b) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
Yad a ev ->Y8 a ->
(forall h,reached YA a(Yh(Yaz(w2n op)))h ->
Yl h=Yl(Ya0 a(n2w(w2n op))) ->
forall pre,evaluate(YeA(w2n op),h)=(None,pre) ->lower+1<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0).
Proof.
intros Root Heads Paid(x&pc&Prefix&Past&On&Run&Again&Time& -> &Pc&NC)Site Fetch No Op Body ev rec Ex Fr Gap Buf Arena h AtH En pre Exec Cut.
assert(Writer:List.In(w2n op)Yfw)by(destruct Op as[->| ->];unfold Yfw;cbn[List.In];auto 20).
set(y:=YjJ(dec_clock x)b pc)in*.
destruct(YaN YI YV(dec_clock x))as(j&W).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YBg(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Paid head x y j Root Prefix On Run Again ltac:(lia) (Heads x Past On ltac:(lia))W pc b op AS(NC j)
N1 N2 ltac:(intros[I _];contradiction)NK Pc(Yn _ _ _ _ _ _ Root Site)Body eq_refl Fetch Op ev rec Ex Fr Gap)
as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buf Arena h pre AtH En Exec Cut))).
Qed.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Definition history_creation_words(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),YwL L s a b lower ->
reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->(w2n op=240 \/w2n op=245) ->evaluate(YA,a)=(None,b) ->
lower<clock b ->YdD L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\0<Ybi a ev 16) ->
Yy a<>Yy s ->Keep a b.

Theorem history_paid_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start driver head ->
Yb1 start lower ->YbM bs tx log bo arr floor ->
Yi4 head msg owns ->w2n(YE bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
history_creation_words head lower ->
history_paid_creation_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
tauto. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YCf a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyG start a(lower+1)M(Qau.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YkZ bs tx msg fence first pre ev).
{ destruct(classic(YsM pre ev rec tail))as[Saved|Missing].
- exact(YtT pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yt8 head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
pose proof(proj1(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query))))as Paid.
pose proof(YijT start head a b L lower op Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_&JL&BO&_).
exact(history_paid_dispatch_word owns c len addr input ctxt s0 k(lower+1)a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T
(YfT bs tx msg fence first pre a ev Eq Target)Jname Fields R(Incl c len Own)WordIn ltac:(lia)ltac:(lia)ltac:(lia)).
Qed.
End History.
End Qccl.

Module Qccm.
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
Import ReceiptHistoryCoveredTransfer QccF ReceiptHistoryRelocationStep QccG QaC Qaz QaR Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_indexed_commit input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->
reached YA d(Yh guestFn_modify_state_commit)en ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
history_relocation_step log en t bs tx msg fence first.
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))as Me.
destruct(YVU input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:Yow tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(history_covered_account_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(history_created_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).

Theorem history_nonce_word(X:word 64->N->Prop)base len watch input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d nonce s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Y7 s bs tx msg fence first X ->X base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory t watch=memory s watch.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time RX Reg Cell JL BL WL WH.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z/\Key z/\Yb6 s z bs tx msg fence first/\
memory z watch=memory s watch).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yb9 s g _ _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Created). }
pose proof(proj1(proj2 L))as ReadIx.
pose proof(transfer_getter_tracked input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia)Floor ca(Ywd bs tx msg fence first g ca Kg ReadIx)Arg
(conj(proj1 L)ReadIx)X(Ya1 s g _ _ _ _ _ E X RX)watch
(conj WL(ex_intro _ base(ex_intro _ len(conj Reg Cell)))))as W.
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
- split;[|rewrite W,(f_equal memory E:memory g=memory s);reflexivity].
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
pose proof(history_indexed_commit input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as Keep.
pose proof(proj1(Yxt z u _ _ _ _ _ hp top Frame X(Rz X RX)))as Ru.
rewrite(f_equal memory End:memory t=memory last),(proj2(Keep X Ru)base len Reg(conj JL BL)watch Cell).
rewrite(table_older_words _ _ _ _ Frame watch);[exact Wz|].
destruct Live as(h&_&_&_&Ptr&_&_&_&TF&FM&Msg&Fit&_).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold Yo in Ptr,Old;rewrite Old in Ptr;injection Ptr as<-.
lia.
Qed.
End Qccm.

Module Qccn.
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
Import Qya Qbep QeE Qar QkY QcLF QcLE QIG QcLN Qan QaJ QbT Qab Qai QJ Qcd QcUx QcV9 Qni QhH Qaa QN QG Qaz Qeb QaA QaB Qhh Qb6 QbeV QVS QY QT QU QQ Qac Qag QiD QzR Qaq QdF Qas QaQ Qad Qbt QaW Qcp Qay Qae.
Import Qccm ReceiptHistoryCoveredDestroy ReceiptHistoryRelocationStep QaC QaR.
Local Opaque evaluate guestAst Yi.
Open Scope N_scope.

Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdX 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem history_created_mark {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
Ycb s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
forall X:word 64->N->Prop,Y7 s bs tx msg fence first X ->
forall ptr len a,X ptr len ->YB ptr len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaD created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Ypb in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&
Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybl s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yx stored=Yx row)
by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=panSem.Word(Yx stored))in Stored;
change(Yj s tx 56=panSem.Word(Yx row))in Cell;congruence).
rewrite Val in Slot.
destruct(Yk9 s mid 56 "addr" tx(Yx row)addr(proj1 Map)Ts Slot Addr Mark)
as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=panSem.Word(Yx row))
by(change(Yj(Yl en)tx 56=panSem.Word(Yx row));rewrite Entry;exact Cell).
pose proof(Yel s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(YhG s en hp row(f_equal(@memory 64 F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(YgVj en bs tx msg fence first addr created_row hp row
(Yb9 s en bs tx msg fence first addr(Ya1 s en _ _ _ _ _ Entry)Safe)
Member eq_refl Ce Pe(proj1 RowE))as Query.
intros X RX ptr0 len0 a Part InA.
pose proof(Ya1 s en bs tx msg fence first Entry X RX)as RE.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid en bs tx msg fence first base X(proj1 LiveE)RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf2m en(Yx row)addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(Yf2p en fin bs tx msg fence first created_row(Yx row)addr(n2w 1)value
O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(_&W&_).
change(memory(Yl mid)a=memory(Yl s)a).
rewrite Exit,<-Entry.
exact(W ptr0 len0 a(or_intror Part)InA).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_creation_prelude(X:word 64->N->Prop)base len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Yge s ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Ycb s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(Yge,s)=(None,z) ->
Y7 s bs tx msg fence first X ->X base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory z watch=memory s watch.
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre RX Reg W JL BL WL WH.
destruct(YVU input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)
as(_&_&Before&After&_).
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
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
pose proof(Ya1 s a _ _ _ _ _ A X RX)as RA.
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd).
destruct(YVU input ctxt s0 k d _ a bs pl rows n bo arr tx log builder msg fence first D Root Ra(proj1 Ta)Ja)
as(Order&Buf&_&_&Cap).
destruct Ta as(Live&Ix&Fields&Links).
destruct(proj2(history_covered_destroy_storage a b bs pl rows n bo arr tx log builder msg fence first ret
Ma Live Ix Fields Links Order Buf Before After Ja Cap Del)X RA)as(RB&Saved).
pose proof(Ya1 b c _ _ _ _ _ B X RB)as RC.
pose proof(Ya1 v e _ _ _ _ _ E X(Keep X RC))as RE.
rewrite(f_equal memory F:memory z=memory f).
rewrite(history_nonce_word X base len watch input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia)RE Reg W JL BL WL WH).
rewrite(f_equal memory E:memory e=memory v).
rewrite(history_created_mark c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark X RC base len watch Reg W).
rewrite(f_equal memory B:memory c=memory b),(Saved base len Reg(conj JL BL)watch W).
now rewrite(f_equal memory A:memory a=memory s).
Qed.
End Qccn.

Module Qcco.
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
Import Qhh Qya Qbew QKx QeE Qar QY Qgu QU QcLE QIG QcLW QyR QaJ QZ Qap Qaj QaC Qsu Quo QQ QcOT Qab Qai QAe QJ Qcd Qac QPv QcR8 QcR9 QC1 Q7G QcXk QcOU Qni QC7 QhH Qvu Qaa QN QkE QG QM6 Qaz Qav Qccn Qb6 QaR Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma history_creation_throw(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 w bs tx msg fence first X ->X base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yvu w msg ->evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
memory last watch=memory w watch.
Proof.
intros D start builder RX Reg Word JL BL WL WH U P Root Rd Body Cut Journal(Bank&Quiet&Words&Ix&Pack)Launch Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YUH w bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&_&_&_&_&_&Sp&_).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:Yi4U w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Yi4V msg w last ex(proj1 Mw)Seed Run)as(s&z& (_&Kind&Name) &At&Frame&Pre&Data).
destruct(Ynz w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts&Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yj s m 32=panSem.Word ca)by(unfold Yj;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
rewrite(f_equal fst Data:memory last=memory z).
rewrite(history_creation_prelude X base len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre
(Ya1 w s _ _ _ _ _ Frame X RX)Reg Word JL BL WL WH).
now rewrite(f_equal memory Frame:memory s=memory w).
Qed.

Lemma history_creation_open(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 w bs tx msg fence first X ->X base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yvu w msg ->evaluate(YhO,w)=(None,mid) ->
exists child z last rv,reached YA a YfE z/\
YWH z ev rec child(n2w 2) /\YiP z(strlit "csnap"::YfD) /\
Y8 z/\(Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first z/\memory z watch=memory w watch) /\
Yvu z msg/\evaluate(YfE,z)=(Some(panSem.Return rv),last) /\Yl mid=Yl last.
Proof.
intros D start builder RX Reg Word JL BL WL WH U P Root Rd Body Cut Fr Gap Journal(Bank&Quiet&Words&Ix&Pack)Launch Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiDK w mid ev rec(proj1 Mw)(proj2(YiAV w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)
as(child&s&z&caller&last&rv&Same&Seed&Kind&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
subst caller.
pose proof(Yn _ _ _ _ _ _ Rd At)as Visit.
pose proof(Yn _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YiDL w s msg Frame Seed Launch)as Start.
destruct(YUH s bs pl rows n bo arr tx log builder msg fence first Start
(Yfo w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yi4Q s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yi4R input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgV e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YiKE bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YiAW bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(YeV s ev rec(proj1(proj1(YgV e w s ev rec Frame Bank))))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(YiK3 a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q&W).
assert(Time:lower<=clock(snd(evaluate(YA,a))))by(now rewrite Body).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj
(YXb input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO Exit))))))).
{ split.
- pose proof(proj1(YVU input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 T)J))as Order.
refine(conj Iz(conj Q(conj W(conj(YiKB z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(Yib a w z _ _ _ _ _ _ Pack
(Yib w s z _ _ _ _ _ _(Yof w s _ _ _ _ _ _ Frame)Step)).
- rewrite(history_creation_prelude X base len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre
(Ya1 w s _ _ _ _ _ Frame X RX)Reg Word JL BL WL WH).
now rewrite(f_equal memory Frame:memory s=memory w). }
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a YfE z _ D Root Visit(proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Yb9 s z _ _ _ _ _ _ All Cr)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact MarkS.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End Qcco.

Module Qccp.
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
Import QFa Qhh Qya QOM QRj QPq QON QB2 QQ0 QI0 Qef Qb6 Qtz QeE Qar QY Qgu QT Qah Qda QU QIG Qci QcR Qjt Qan QaJ QZ QbF Qap Qbh QaF Qaj QaC QbI QQ QbT Qab Qai QAU Qaf QAe QJ Qcd Qac QPv QC1 QRz Qni QRA QRB QRw QRC QC7 QhH Qvu Qqy Qaa QN QkE QdF QG QM6 Qad Qbi QaW Qav Qcci Qcch Qcco QaR Q7G Qaq Qaz QKx Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).

Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Lemma history_creation_child base len watch input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
Y7 entry bs tx msg fence first X ->X base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory entry watch=memory pre watch ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->
Yd7(w2n cr)(globals entry) ->YgM entry child(cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->
Ycv bs tx msg fence first entry sender ->Ycv bs tx msg fence first entry recipient ->
memory final watch=memory pre watch.
Proof.
intros D start U P R RX Reg Word JL BL WL WH Old Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(proj2(history_paid_start pre bs pl rows n bo arr tx log builder msg fence first watch WL WH entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YOD pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(YgK entry p _ _ _ _ _ recipient(Ya1 entry p _ _ _ _ _ E)C)as Key.
pose proof(Ygin input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgK entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)Key)as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(Ya1 entry p _ _ _ _ _ E X RX)as RP.
refine(history_paid_prologue pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed(eq_trans(f_equal(fun x=>memory x watch)E)Old))Body Flow Cut _
(history_paid_dispatch pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k p child D Visit Act Fr Low)).
- change(YgM(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbK _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qci.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(Yn _ _ _ _ _ _ At Seen)as Read.
refine(Yfva input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good Prev.
split.
2:{ exact(eq_trans(proj2(history_switch_word X base len watch builder input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Visit RP Reg Word JL WH Body Cut Act Fr(eq_trans(Cells _ _)Ptr)
(proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgK entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)
Key site s args b ls rt Reach Here Enter outcome t Call Good))(proj2 Prev)). }
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
Lemma history_creation_target(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u e z last:S)ev rec bs pl rows n bo arr tx log buf msg fence first m v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached YA a YfE z ->
YWH z ev rec m(n2w 2) ->YiP z(strlit "csnap"::YfD) ->
Y8 z ->Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->
Yvu z msg ->evaluate(YfE,z)=(Some(panSem.Return v),last) ->
memory last watch=memory z watch.
Proof.
intros D boot builder RX Reg Word JL BL WL WH U P Site DRun Time Fr Sep J0 Reach(_&Ez&Cz&Cm&Kind)Sc Arena(Bank&_&_&Ix&Pack)Launch Eval.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Reach))as Mz.
destruct(YUH z bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(Tbl&Floor&cm&ca&sender&sp&fp&Cm0&Target&K&From&Sender&_&_&Room&Ptr&_).
unfold Ya in Cm0;rewrite Cm in Cm0;injection Cm0 as<-.
destruct(YeV z ev rec(proj1(proj1 Bank)))as(top&H&Bound0&Cap).
rewrite Ptr in H;injection H as<-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YiKo YA a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)
as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&
Record&Other&Call&End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YUr op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ynz z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp&Kp).
pose proof(YUq op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact From|rewrite Yq by lia;lia]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgK z entry _ _ _ _ _ sender
(YeL z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(Yn _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ At DRun Call)).

assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
assert(Id:Ym1 entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Te)))as Fields.
unfold Yga;split;apply Fields;cbn[tx_rows List.In];tauto. }
rewrite(f_equal fst End:memory last=memory final).
assert(Below:w2n watch<scratchStart).
{ destruct(proj1 Tbl)as(hp&_&_&_&_&_&Lim&_&TF&FM&Top&FH&_).
change(w2n Yz)with scratchStart in Lim;lia. }
rewrite<-(Lower watch Below).
exact(history_creation_child entry bs pl rows n bo arr tx log buf X msg fence first base len watch input ctxt s0 k lower entry final child cr m sender ca out
D U P Entry(proj1 Switch X(Ya1 z op _ _ _ _ _ E X(proj1(Pack X RX))))Reg Word JL BL WL WH eq_refl
Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Id)Journal Sent To SenderEntry(or_intror Ke)).
Qed.

Import Qsu QyR QcOU.
Lemma history_creation_sc(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log buf msg fence first r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yvu w msg ->evaluate(YhO,w)=(r,mid) ->
(r=None \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
memory mid watch=memory w watch.
Proof.
intros D start builder RX Reg Word JL BL WL WH U P Root Rd Body Cut Fr Gap Journal Live Launch Run Cases.
pose proof(proj1(proj2(proj2(proj2(proj2 Live)))X RX))as RW.
destruct Cases as[->|(ex& ->)].
- destruct(history_creation_open X base len watch input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first
D RW Reg Word JL BL WL WH U P Root Rd Body Cut Fr Gap Journal Live Launch Run)
as(child&z&last&rv&Vis&Bind&Keys&Ga& (Lz&Kept) &SeedZ&Call&Exit).
rewrite(f_equal memory Exit:memory mid=memory last).
exact(eq_trans(history_creation_target X base len watch input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log buf msg fence first child rv
D RX Reg Word JL BL WL WH U P Root Body Cut Fr Gap Journal Vis Bind Keys Ga Lz SeedZ Call)Kept).
- exact(history_creation_throw X base len watch input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first ex
D RW Reg Word JL BL WL WH U P Root Rd Body Cut Journal Live Launch Run).
Qed.
End Qccp.

Module Qccq.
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
Import ListNotations.
Import QaA Qbbp Qbbu Qbbs Qbbv Qbbw Qbmr Qw3 Qb6 Qbc0 Qfn Qbc4 Qbbz QEl Qb9J Qar QT QU QRe Qan QaJ QaF Qaj QaC QgL Quo QQ QbT Qab Qai QJ Qcd Qgr Qac Qni QhH Qqy Qnx Qaa QN Qnw QG Qad QdE QcB.
Open Scope N_scope.
Import QaR QR1 Qxe Qb3M QcLZ.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Theorem deploy_checks_word X watch main sys input ctxt s0 k(s t:S)sp key ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys deploy_checks s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ye2 s bs 72 20 key ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
Y7 s bs tx msg fence first X ->tracked X bs watch ->
memory t watch=memory s watch.
Proof.
intros D start builder Sys Visit U P Run Low Sp Floor Sponge Key Bk Ix RX Track.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgbW _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(f_equal(fun x:S=>memory x watch)Eq). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycl s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf5z x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G&hp&H&Fit).
pose proof(YnC s x bs 72 20 key Ex Bk)as Bx.
pose proof(Ygb6 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(Yfo s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4b input ctxt s0 k a D Root)as(bs0&nib&B&Nib&Bound).
pose proof(proj1 Iy)as(h2&os&fs&warm2&HH&Align&Hi&BT&TF&FM&MF&Fh&BG&_).
rewrite(f_equal globals Ea:globals a=globals y),BG in B;injection B as<-.
unfold Yo in H,HH;rewrite H in HH;injection HH as<-.
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yid x bs tx msg fence first O X R(Yg7 s x _ _ _ _ _ X Ex RX))as Joined.
destruct(Ygb2 x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)
ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity))as(Y&Keep).
assert(T:tracked Both bs watch).
{ destruct Track as(W&base&len&Reg&Cell);split;[exact W|exists base,len;exact(conj(or_intror Reg)Cell)]. }
pose proof(tracked_below y bs tx msg fence first Both hp watch Y H T)as Room.
pose proof(proj1 T)as WL.
rewrite(f_equal memory Et:memory t=memory b), <- (f_equal memory Ex:memory x=memory s), <- (Keep bs watch T), <- (f_equal memory Ea:memory a=memory y).
apply(YDq a b watch q(proj1 Ma));[|exact Read].
exact(YDG input ctxt s0 k a b hp nib watch lower q D Root Ha Hi Room Nib ltac:(lia)ltac:(lia)U P Read ltac:(lia)).
Qed.
End Qccq.

Module Qccr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiV Qeo Qbg QxJ Qar QyK Qe2 QT Qog Qa3 QU Q8J Qap QaK QaG QbU Q0y QaC QT3 QD5 Qbq QpP QbNF Qkb Qsu Qyx QQ QqE Qhz Qab Q3O Qao Qbw Qag Q7G QcRD QcRF QcOK QhH Qvu Qqy Qkw QhT QN Qa2 QEo Qad Qam Qay Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first watch:word 64).
Let builder:=BuilderKeyBuffer buf.
Local Abbreviation Live:=(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Definition creation_watch(x:S):=Live x/\memory x watch=memory a watch.
Hypothesis Below:w2n watch+8<=scratchStart.

Lemma YijU(x z:S):
YH ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i(184::Yjv) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
creation_watch x ->qbb o ev rec z ->creation_watch z.
Proof.
intros Fr Gap G D B Keep(L&Ix)Iz.
split;[exact(YiKI a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap G D B Keep L Iz)|].
rewrite<-Ix;apply Keep;intros i I;apply Yp5;[exact Fr|cbn[Yjv List.In]in I;intuition lia|lia].
Qed.

Lemma YijV(x z:S):
YH ev ->w2n rec+104<=w2n ev ->Yy z=Yy x ->
memaddrs z=memaddrs x ->be z=be x ->creation_watch x ->creation_watch z.
Proof.
intros Fr Gap E D B L.
exact(YijU x z Fr Gap(f_equal snd E:globals z=globals x)D B
(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(Ypa o x z ev rec E(proj1(proj1 L)))).
Qed.

Lemma YijW(x z:S)dst val r:
YH ev ->w2n rec+104<=w2n ev ->Yvn[64;72;184]dst val=true ->
creation_watch x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaW r ->creation_watch z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1 L))as Ix.
pose proof(YfzO x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(YijU x z Fe Gap(proj2(Ybj _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Yjv]in In|-*;tauto.
Qed.

Lemma YijX(x z:S)r:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->creation_watch x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaW r ->creation_watch z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(YfzN x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YDu HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YAd _(Ym7 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qay.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbC _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y6L entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YijU x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Yjv List.In]in I|-*;tauto.
Qed.
Lemma creation_watch_gas root(h:S)site f args:
mapped h ->YH ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->
YN site f args ->YcE root h creation_watch site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 L))as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::Yjv) ->q<>(ev+n2w i)%w) ->
forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Yjv List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(YfzM root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YijU x z Fr Gap
(YfZU c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YGl c z ev _ YbNy r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yfz8 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YfZT Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YijU x z Fr Gap
(YfZV c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YGl c z ev _[strlit "min"]r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.

Lemma YijY root(h:S)site f args:
mapped h ->YH ev ->w2n rec+104<=w2n ev ->
YcH f=true ->YN site f args ->YcE root h creation_watch site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At(L&BundleX)Enter Run Flow.
split;[exact(YiKN a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(YDi root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
rewrite<-BundleX;exact(Low watch Below).
Qed.
Lemma YijZ(s t:S)stmt r writers:
Yj3 YKc(YFe writers)stmt=true ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->creation_watch s ->
(forall site f args,writers f=true ->YN site f args ->
Yhx stmt s creation_watch site f args) ->
evaluate(stmt,s)=(r,t) ->YaW r ->creation_watch t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>YijV x z Fe Gap)as T.
refine(YEc stmt s creation_watch(fun p=>YKc p||arithmetic_read_only(arithmetic_reader 5)p)
(YEy(YFe writers))M(fun x z _=>T x z)_ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(Ydk _(YbQ 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YKc in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfZL in Rc;subst q.
exact(YijX x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(YijW x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Ytg;exact(reader_invocation stmt s creation_watch f Ar T M site args Here). }
unfold YFe in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Ytg.
exact(YijY stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytg;exact(reader_invocation stmt s creation_watch _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Ytg.
exact(creation_watch_gas stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Ytg.
exact(creation_watch_gas stmt s site f args M Fe Gap(or_intror Credit)Here).
+exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
End Qccr.

Module Qccs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfD Qef QcLu QcLt QcM3 QaJ Qsz Qa8 QA1 QcNy QZs Q5v Qai QcOH QcOd Qaa QtX Qbg QbcV Qbc6 QJj QRD QbcC QbcB Qbc7 QyK QY QT QcM0 QbEU Qan QZ Qap Qcb QXU Qbq QRo QpW Qyx QQ QeF Qab Qao QJ Qbw QcOF QN QG Qad Qae QcOG QS8 Qccd Qcbe QaR Qaq QaF.
Import lemmas.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Local Abbreviation Scratch:=(fun x:S=>Yb4 x Yc8 Yc7 YG).


Import Qax QcG QcY Qdx QcU Qeq.
Lemma creation_output_region(h en:S)second msg f args size b(hp:word 64):
mapped h ->Yhyu h msg ->output_callee f size b ->
reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->
Yo en(Yab hp size) ->w2n hp<=w2n Yz ->
w2n YG<=w2n(msg+n2w 32)%w/\w2n(msg+n2w 32)%w+8<=w2n hp/\w2n msg+176<=w2n hp.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&R&Low)Kind Visit Ptr Top.
destruct R as(q&old&fresh&warm&P&_&Cap&A&B&C&D&E&_).
assert(Init:YjA(Yks(w2n msg+176+88))h)by(exists q;split;[exact P|lia]).
assert(Obs:YiCd(panLang.Call(Some(None,None))f args)=true).
{ destruct Kind as[(_& -> &_)|(_& [(-> &_)|(-> &_)])];vm_compute;reflexivity. }
destruct(Yo9 YiCd _ h en _ _(proj1 YiCe)
(proj1 M)(proj2 YiCe second)Init Visit Obs)as(stop&Hp&Floor&_).
unfold Yo in Ptr;rewrite Ptr in Hp;injection Hp as<-.
assert(Sz:w2n size<=32)by(destruct Kind as[(-> &_)|(-> &_)];vm_compute;discriminate).
change(w2n Yz)with 2952790016 in*.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
unfold Yab in Floor;rewrite w2n_align in Floor.
unfold word_add in Floor;rewrite !w2n_n2w in Floor;change(w2n(n2w 7:word 64))with 7 in Floor;
change(dimword 64)with 18446744073709551616 in Floor.
rewrite !N.mod_small in Floor by lia;change(2^3)with 8 in Floor.
pose proof(N.div_mod(w2n hp+(w2n size+7))8 ltac:(discriminate));lia.
Qed.

Lemma history_creation_pair(h:S)ev rec second msg watch:
Yhyu h msg ->w2n YG<=w2n watch ->w2n watch+8<=w2n msg+176 ->
mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->
Y3u(creation_prefix second)h(launch_cell h ev rec watch 0).
Proof.
intros Root Floor EndWatch M Layout Fe Gap.
apply Ygbo;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygcc h en second _ M Layout Visit)as ScratchE.
destruct(Ygbr en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
assert(Ptr:Yo e(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Post:fresh_output x z hp(Yab hp size)).
{ refine(Ygbp x e z hp size b val P Cap Room Mem Gl D B Run _).
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygbq e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi68 e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi69 e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run). }
split;[exact(Yi6A x z h ev rec hp(Yab hp size)Fe Gap Post(proj1 I))|].
rewrite<-(proj2 I);unfold Yj.
rewrite(proj1 WORD_ADD_0).
destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yo in P;rewrite Hp in P;injection P as ->.
destruct(creation_output_region h en second msg f args size b _ M Root Kind Visit Ptr Top)as(Lo&Hi&TopMsg).
exact(fresh_low _ _ _ _ Post _ Floor ltac:(lia)).
Qed.

Lemma history_creation_setup(owns:word 64->N->Prop)base len watch input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Yb4 e Yc8 Yc7 YG ->
QcM3.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
Y7 e bs tx msg fence first owns ->owns base len ->YB base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->
launch_cell e ev rec watch 0 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed RX Owned Cell WL WH pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:Yhyu e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
pose proof RX as(hp0&os&fs&ws&_&_&Max&_&_&_&Mf&Fh&_).
change(w2n hp0<=scratchStart)in Max.
assert(Loc:YQD ev watch 0)by(right;rewrite(proj1 WORD_ADD_0);lia).
refine(YiCj watch 0 start e pre e d ev rec r Loc C Root M Fr Gap _
(history_creation_pair e ev rec d msg watch Msg ltac:(lia)WH M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live&Slot0)Enter Body Fl.
destruct Seed as(I& (Idx&Target) &_).
split.
- refine(proj1(YiC0 input ctxt s0 k lower a u e e ev rec Yjh(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yi5g start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret
C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite<-Slot0.
destruct(YrZ a u e x z Yjh(Yh guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
destruct(Yi5f start e x ev rec site args C Root M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YBE e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(Dom&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YKf 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ylm bs tx msg fence first e x addr Pass))
as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgjJ e x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
destruct(Pass owns RX)as(Y&Ry&Incl).
unfold Yj;rewrite(proj1 WORD_ADD_0).
refine(proj1(receipt_lookup_packet_watch x watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix
(or_introl(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr _)).
split;[reflexivity|exists Y;split;[exact Ry|split;[exact WL|exists base,len;exact(conj(Incl base len Owned)Cell)]]].
Qed.
End Qccs.

Module Qcct.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbJ QbVy QYG QHK QbfV Qef Qar QT Qke Q8J QcMW Qnk Qan QaJ QbF Qap Qbr QaF Qaj QaC QgL Qbq Qsz QQ Qa8 QsN QnT Qab QA1 Qai Qao QJ Qcd QcOL Q7G QWg QcPN Qni QhT Qnx Qaa QN Qa2 QG Qam.
Open Scope N_scope.
Import Qccd Qcbe QaR Qaq Qccr Qccs.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma creation_sender_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YF h ev ->Ybh h ->
YdR h bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
YN site(strlit "get_account")args ->
Yhx(before_mark gc_m1 YbB)h
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "get_account")args.
Proof.
intros Decl start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(L&Seed)Enter Body Fl.
split;[exact(YiK4 input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_&_&_&Index&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Yi8F h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkH h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YrZ a u h x z gc_m1 YbB site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(proj1(receipt_lookup_packet_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr
Decl U P(Yn _ _ _ _ _ _ Site Rp)Lz Mx Enter Body Fl Floor Index
(or_introl(Ywd bs tx msg fence first x addr Key(proj2(proj2 Index))))Addr _)).
split;[exact Seed|exists X;split;[exact(proj1(Pack X RA))|split;[exact WL|exists base,len;exact(conj Reg Word)]]].
Qed.

Lemma creation_watch_prefix(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
evaluate(before_mark gc_m1 YbB,h)=(r,t) ->YaW r ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch t.
Proof.
intros D start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YijZ a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h t _ r YYI
(proj1 YiCu)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold YYI in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(creation_sender_watch X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
D RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End Qcct.

Module Qccu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qef Qch Qsk QjP QyK Qke Q8J Qan QaJ Qap Qbr QaC QaU QCd Qbq QaN QQ Qa8 Qab Qai Qao QJ Qcd Qac Qag QcOL Qcct QcOK QhT QN QG QRT.
Open Scope N_scope.
Import QaR Qaq Qccr.

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first watch:word 64).
Hypothesis Below:w2n watch+8<=scratchStart.
Local Abbreviation Live:=(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch).

Lemma creation_watch_stage(en:S)p mark c yes b(s t:S)r arm:
mapped en ->YH ev ->w2n rec+104<=w2n ev ->
prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaW v ->Live y) ->
Yj3 YKc(YFe arm)yes=true ->
(forall u,reached YbB en yes u ->forall site f args,arm f=true ->YN site f args ->
Yhx yes u Live site f args) ->
reached YbB en p s ->evaluate(p,s)=(r,t) ->Yaf r ->
Live t \/exists m last,reached YbB en b m/\Live m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\
reached YbB en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgF _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDo _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YQ _ _ _ _ Exec Ms)as Mp.
refine(YijV a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below pre u Fr Gap
(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaW v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YijZ a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YijV a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap
(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma creation_watch_first_cut(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached YbB h YgH m/\P m/\evaluate(YgH,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
refine(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ h t r
(fun _=>false)M Fr Gap C1 _(proj1(proj2 YiCu))_(reached_root _ _)Run Flow).
- intros y v;exact(creation_watch_prefix X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma creation_watch_to_nonce(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall m,reached YbB h YgH m ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->
forall site f args,YNh f=true ->YN site f args ->
Yhx(before_mark gc_m2 YgH)m
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site f args) ->
(forall x,reached YbB h gc_col x ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx gc_col x
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached YbB h YcR m/\P m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(creation_watch_first_cut X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct YiCu as(_&_&K&J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 YgH,m)=(v,y) ->YaW v ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch y).
{ intros y v;exact(YijZ a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below m y _ v YNh
K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ m last r
YO4 M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YO4 in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Body&Final)].
- left;exact(YijV a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap
(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End Qccu.

Module Qccv.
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
Import ListNotations.
Import QaA QbJ QUv Qhh Qw3 Qb6 Qblj QbN3 QEl Qar QY QT QU Qke QcLf QcLe QcLg Qly Qap Qbr QaC QgL Quo Qsz QQ QgD QR1 Qbn QjV Qao Qac Qbgb QcRC QcRB Qni QhH QhT Qjh QN Qaq Qas Qa2 QaQ Qad Qcp.
Open Scope N_scope.
Import Qccr QaR.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_warm_word(X:word 64->N->Prop)base len watch(s t:S)ev bs pl rows n bo arr tx log buf msg fence first ca:
let builder:=BuilderKeyBuffer buf in
Y7 s bs tx msg fence first X ->X base len ->YB base len watch ->
mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Yj s msg 152 ->YjK s msg 152 ->
Ya s(strlit "contract_address")ca ->Ycb s bs tx msg fence first ca ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YtF,s)=(None,t) ->
memory t watch=memory s watch.
Proof.
intros builder RX Reg Cell M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi4n s t ev(Yx r)ca M K Ev(conj D(eq_trans Link Slot))Run)
as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yx r))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(YhG s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi4l en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
pose proof(Yid en bs tx msg fence first _ X Rm
(Yg7 s en _ _ _ _ _ X Entry RX))as Both.
destruct(Yi4m en fin bs tx msg fence first r hp ca(n2w 1)rv
(fun b l=>YS bs pl rows n bo arr tx log builder fence first b l \/X b l)
ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)
Me Both(or_introl SlotE)Re H Query Tab Key V SetCall)as(_&Keep&_).
rewrite(f_equal memory Exit:memory t=memory fin), <- (f_equal memory Entry:memory en=memory s).
exact(Keep base len watch(or_intror Reg)Cell).
Qed.

Lemma Yija(X:word 64->N->Prop)base len watch(a e o s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yj s ev 168=Yj s msg 152 ->YjK s msg 152 ->
Ya s(strlit "contract_address")ca ->Ycb s bs tx msg fence first ca ->
YN site(strlit "warm_address")args ->
Yhx(before_mark gc_m2 YgH)s
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "warm_address")args.
Proof.
intros builder RA Reg Cell M Fr Gap Link Tr K Created Here x p ls rt r z Route(L&Seed)Enter Body Fl.
split;[exact(YiKH a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
M Fr Gap Link Tr K Created Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(Ix&Quiet&Words&Idx&Pack).
assert(E:x=s/\args=QUv.YnO).
{ change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeQF _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y18(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiKG s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
rewrite<-Seed, <- (f_equal memory Exit:memory t=memory z).
exact(creation_warm_word X base len watch s t ev bs pl rows n bo arr tx log buf msg fence first ca
(proj1(Pack X RA))Reg Cell M Fr Ev Link Tr K Created Idx Run).
Qed.
End Qccv.

Module Qccw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbJ Qbg QUv Qhh Qb6 Qbbf Qar QT QU Qke Q8J QcLh QcMY QcLf QcLg Qnk Qly Qan QaJ Qap Qbr Qaj QaC QgL QaU Quo Qsz QQ QbT Qab Qai QjV Qao QJ Qcd Qac QcRI QcRA Qccu Qccv QoY QRU Qni QhT Qjh Qaa QN QkE Qa2 QG.
Open Scope N_scope.
Import QaR Qaq Qccr.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Import Qcbr Qxe QR1.
Theorem created_alive_word input ctxt s0 k sys(en z:S)ret lower bs pl rows n bo arr tx log buf msg fence first target X watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->w2n YG<=w2n bs ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->
Y7 en bs tx msg fence first X ->tracked X bs watch ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->memory z watch=memory en watch.
Proof.
intros D start main builder Sys Visit U P Time Sponge Ix Addr Mode RX Track Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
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
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Yk3 x bs tx msg fence first target
(Yb9 en x _ _ _ _ _ _(Ya1 en x _ _ _ _ _ eq_refl)Mode)(proj2(proj2 I)))as(Kp&Kb).
pose proof(proj2(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_intror(conj Kp Kb))eq_refl(proj1 I)
X(Yg7 en x _ _ _ _ _ X eq_refl RX))watch Track)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
exact(eq_trans(f_equal(fun g=>fst g watch)Data)Mid).
Qed.

Lemma creation_alive_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Y9b s ev bs tx msg fence first ca ->
YN site(strlit "is_account_alive")args ->
Yhx(before_mark gc_m2 YgH)s
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "is_account_alive")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle)Enter Body Fl.
split;[exact(YiKT input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YgA _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y6S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YhN(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfo w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 w en bs tx msg fence first ca(Ya1 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
rewrite<-Bundle.
refine(created_alive_word input ctxt s0 k a en z rv lower bs pl rows n bo arr tx log buf msg fence first ca X watch
D Site Rp U P Lz Floor Index Addr Cx(Yg7 w en _ _ _ _ _ X eq_refl(proj1(Pack X RA)))_ Body).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.
Lemma watch_to_deploy_sites(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y5C h ev bs tx msg fence first ->
Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjK h msg 152 ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall m,reached YbB h YgH m ->
Y9b m ev bs tx msg fence first ca ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->
forall site args,YN site(strlit "account_deployable")args ->
Yhx(before_mark gc_m2 YgH)m
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args) ->
(forall x,reached YbB h gc_col x ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx gc_col x
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached YbB h YcR m/\P m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
refine(creation_watch_to_nonce X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yi8L input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YNh in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Link&T&Arg&C&_).
exact(Yija X base len watch a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
RA Reg Cell Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D RA Reg Cell WL Below U P Site(Yn _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End Qccw.

Module Qccx.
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
Import QbJ QbbT QbZW QUv Qhh Qbbp Qb6 Qar QT QU Qke QcLq QcLx QcLh QcMY QcLf QcLg Qly Qan QcA QaJ Qap QSs Qbr QaF Qaj QaC QgL QaU Quo Qsz QQ QbT Qa8 Qe8 Qab Qai Qbn QjV Qaf Qao QJ Qcd Qac Qccq Qxe QR1 Q9q QcRJ QcRM Qccw QWg QcPN Qni QhH Qbz QhT Qfd Qnx Qjh Qaa QN QkE Qa2 QG QdE QcB QRe.
Open Scope N_scope.
Import QaR Qaq Qccr.

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_word X watch main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->
Ycb en bs tx msg fence first target ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Y7 en bs tx msg fence first X ->tracked X bs watch ->
memory z watch=memory en watch.
Proof.
intros D start builder Sys Sub U P Run Low Sp Floor Sponge Order Addr Created Ix RX Track.
pose proof(Yn _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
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
pose proof(YKC e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(Yfo en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(Yk3 e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
pose proof(Yg7 en e _ _ _ _ _ X eq_refl RX)as RE.
pose proof(YiFg(fun _ _=>False)input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
pose proof(history_getter_tracked input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie X RE watch Track)as Held.
rewrite(f_equal memory Frame:memory z=memory last).
refine(eq_trans _ Held).
exact(deploy_checks_word X watch main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Sys(Yn _ _ _ _ _ _ Sub Post)U P Tail ltac:(lia)Sx Floor Sponge Key
(YnC mid x _ _ _ _ eq_refl Bk)Ixx(Yg7 mid x _ _ _ _ _ X eq_refl(proj1(P1 X RE)))Track).
Qed.

Lemma creation_deploy_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Y9b s ev bs tx msg fence first ca ->
YN site(strlit "account_deployable")args ->
Yhx(before_mark gc_m2 YgH)s
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle)Enter Body Fl.
split;[exact(YiKZ input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite Yga4,Yga8 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y6S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Yi4n s w ev(Yaa(memory s)ev 168)ca M K0 Ev
(conj(Ycf s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Warm)
as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw),
(YV4 en endw _(proj1 Me)RunW _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKV input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5T ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKW q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfo x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 x en bs tx msg fence first ca(Ya1 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeV x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
rewrite<-Bundle.
refine(deploy_word X watch YA a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D Site Rp U P Body Lz Sp Lo Floor Order Addr Cx Index(Yg7 x en _ _ _ _ _ X eq_refl(proj1(Pack X RA)))_).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.

Lemma watch_to_nonce_sites(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y5C h ev bs tx msg fence first ->
Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjK h msg 152 ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall x,reached YbB h gc_col x ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx gc_col x
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached YbB h YcR m/\P m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_).
refine(watch_to_deploy_sites X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(creation_deploy_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D RA Reg Cell WL Below U P Site(Yn _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End Qccx.

Module Qccy.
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
Import QbJ QYG Qhh Qya Qef Qb6 QeE Qar QT QU Qke Q6A QEF QcMh QyR QcMY Qly QaJ Qap Qbr QaC QaU Qsz QQ QbT Qe8 Qab Qai Qao QJ Qcd Qac QcNR Qccm QR1 QcRN Qccx QcOa Qni QcOb QhT Qaa QN QdF Qa2 QG Qaz.
Open Scope N_scope.
Import QaR Qaq Qccr.

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_nonce_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
YH ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcR/\root=before_mark Ysg YcR) ->
reached YbB en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,YHE h child msg) ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx root h(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args.
Proof.
intros D start builder RA Reg Cell JL BL WL WH Below U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)
site args Here x p ls rt r z Route(Live&Bundle)Enter Body Fl.
split;[exact(YiKc input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)
site args Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(Yac _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached YA a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh Reach)
(YNe x site _ args p ls rt Here Enter)).
- exact(proj2(YrZ a u h x z Ysg YcR site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8h h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKb x child bs pl rows n bo arr tx log builder msg fence first
(YiAY h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);
cbn[QYG.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(Yjw(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;
pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qef.Ycv bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(Yb9 x c _ _ _ _ _ _(Qb6.Ya1 x c _ _ _ _ _ eq_refl)Created)).
rewrite<-Bundle.
exact(history_nonce_word X base len watch input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time
(Yg7 x c _ _ _ _ _ X eq_refl(proj1(Pack X RA)))Reg Cell JL BL WL WH).
Qed.

Lemma creation_watch_to_start(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YJm a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjK en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch en ->
evaluate(YbB,en)=(r,t) ->Yaf r ->
let Q:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
Q t \/exists m last,reached YbB en YcR m/\Q m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last/\
(exists child,YHE m child msg) /\
(forall site args,YN site(strlit "increment_nonce")args ->
Yhx(before_mark Ysg YcR)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder RA Reg Cell JL BL WL WH Below U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y5C en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached YbB en YgH w ->YiDc msg a w ev).
{ intros w At;exact(proj2(YiDe input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbB en branch h ->(branch=gc_col \/branch=YcR) ->
exists child,YHE h child msg).
{ intros branch h At Kind;refine(YiDb msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiDd msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(creation_nonce_watch X base len watch input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D RA Reg Cell JL BL WL WH Below U P Site R Body Low M Fr Gap)as Nonce.
destruct(watch_to_nonce_sites X base len watch input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D RA Reg Cell WL Below U P Site R Body Low M Gap Sender Arg Key Link Init
(fun h At=>Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At Journal(Contract _ _ At(or_introl eq_refl)))
Run Flow)as[Done|(m&last&Visit&Live&Tail&End)].
- now left.
- pose proof(Contract _ _ Visit(or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce YcR m _(or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End Qccy.

Module Qccz.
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
Import Qhh QNC Qch Qsk Qar QzX QjP Qka QkQ Qqa QT QU Qke Q8J Q6A QyR QcLQ Qkd Qau Qly QaJ Qap Qbr Qaj QaC QaU QCd Qbq QaN QQ Qe8 Qab Qai QfW Qao QJ Qcd Qac Qag QcRP Qccy QcOO Qni QhT Qaa QN QkE Qa2 QG Qaz QRT QnE.
Open Scope N_scope.
Import QaR Qaq Qccr.

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark Ysg YcR).

Lemma creation_child_watch watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->
Yhx(before_mark mark body)h(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "child_message")args.
Proof.
intros D start builder Below U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Live&Bundle)Enter Body Fl.
split;[exact(YiKe input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args
D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Ix&Quiet&Words&Idx&Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgI mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Ywc _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdNv start a YA lower site' x args Map
(Qau.Yae _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YJa(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YVK(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YP7(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
exact(eq_trans(Keep watch Below)Bundle).
Qed.

Lemma creation_launch_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YJm a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjK en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch en ->
evaluate(YbB,en)=(r,t) ->Yaf r ->
let Q:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
Q t \/exists h z w last v,reached YbB en YcR h/\Q h/\Yl t=Yl z/\
evaluate(YcR,h)=(r,z) /\reached YcR h YhO w/\Q w/\
evaluate(YhO,w)=(v,last) /\Yl t=Yl last/\
((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start RA Reg Cell JL BL WL WH Below U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(creation_watch_to_start X base len watch input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca
D RA Reg Cell JL BL WL WH Below U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)
as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaW v ->Q pre).
{ intros pre v Prefix Good.
refine(YijZ a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h pre _ v YSu
YiD4 Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold YSu,YO4 in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(creation_child_watch watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first Ysg YcR site args
D Below U P Site(Yn _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
assert(Cases:evaluate(prefix,h)=(r,z) \/
exists w last,caller_path Ysg(Seq YhO(panLang.Return(panLang.Const(n2w 1))))w YcR h/\
reached YbB en(Seq YhO(panLang.Return(panLang.Const(n2w 1))))w/\
evaluate(Seq YhO(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgF _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YDo _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YijV a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below z t Fr Gap
(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YijV a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below pre w Fr Gap
(eq_sym Data)_ _(Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;
try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiD5 w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End Qccz.

Module Qcd0.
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
Import QZ1 Qhh QBd QKx Qef QH6 QbmC QNC Qar QY QU Qke QcMT Q6A QcMS QVy Qet Qly QaJ QbM Qaj QDW QaC QaU QgF QQ1 Qbq Qsu Quo Qrk QQ QbP Qab Qai Qcg QJ Qac Qag QcOg QcR5 Q7G QwE Qccp Qccz QcQx QeN Qaa QaR QN Qaq QG Qaz QtX Qav.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Lemma creation_word_exit(owns:word 64->N->Prop)base len watch root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first buf d r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first owns ->owns base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yl e=Yl a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
YIo d e ev rec ->
evaluate(Yff d,e)=(r,t) ->Yaf r ->
(forall en,reached(Yff d)e YbB en ->
YJm a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjK en msg 152) ->
(forall pre rr,evaluate(creation_prefix d,e)=(rr,pre) ->YaW rr ->memory pre watch=memory a watch) ->
memory t watch=memory a watch.
Proof.
intros D start builder RA Reg TrackedCell JL BL WL WH Below Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain(_&_&Setup)Run Flow Sender EarlyB.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
pose proof(YiK0 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YQb e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
- exact(EarlyB t _ Early eq_refl).
- destruct(Prefix pre None Pre Logic.I)as(Fields&Cells&Words&Ix&Pass).
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YXl d e en(proj1 Me)At)as(z&Exec&Eq).
rewrite Pre in Exec;injection Exec as<-.
assert(C:YNM a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yy HostMemory.HostMemory)Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(Yfo pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(Yib a pre en _ _ _ _ _ _ Pass(Yof pre en _ _ _ _ _ _ Eq))as Pn.
assert(Ben:memory en watch=memory a watch).
{ rewrite(f_equal memory Eq:memory en=memory pre);exact(EarlyB pre None Pre Logic.I). }
assert(Step:forall rr,evaluate(YbB,en)=(rr,mid) ->Yaf rr ->
memory mid watch=memory a watch/\
(Ya3 mid ev rec \/ (rr=Some(panSem.Return(ValWord(n2w 1))) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Entry).
assert(Init:Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(YgV e pre en ev rec Eq(conj Banks Buffer))(conj _(conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
destruct(creation_launch_watch owns base len watch input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca
D RA Reg TrackedCell JL BL WL WH Below U P Site Rh Body Low Men Gap Seed Arg Key Link Journal(conj Init Ben)BodyRun Good)
as[(((((St&_) &_) &_) &_) &Done)|(h&z&w&last&v&V&Live&Zframe&Rest&Call&Iw&Test&Exit&Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:YqE rr).
{ destruct Cases as[(_&Ret)|(_&Err)];[left;eexists;exact Ret|now right]. }
pose proof(YiDp input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1(proj1 Live))))Call Rest F)as Launch.
split;[|right;destruct Cases as[(_&Ret)|(_&Err)];auto].
rewrite(f_equal memory Exit:memory mid=memory last), <-(proj2 Iw).
refine(history_creation_sc owns base len watch input ctxt s0 k lower a u w last e ev rec bs pl rows n bo arr tx log buf msg fence first v
D RA Reg TrackedCell JL BL WL WH U P Site(Yn _ _ _ _ _ _ Rh(Yn _ _ _ _ _ _ V Call))Body Low Fr Gap Journal(proj1 Iw)Launch Test _).
destruct Cases as[(-> &_)|(-> &Err)];auto. }
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
+rewrite(f_equal memory Back:memory t=memory mid);exact(proj1(Step _ Throw eq_refl)).
+set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QVy.frame_set_var mid _ val _).
rewrite(f_equal memory Back:memory t=memory w).
destruct(Step _ Call Logic.I)as(Bmid&Alt).
rewrite<-Bmid, <- (f_equal memory F:memory post=memory mid).
destruct Alt as[St|[E|(ex&E)]].
*assert(Mp:mapped post)by exact(YQ _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
exact(Ygyc post w
(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr
(YhZ mid post ev rec(f_equal(@Yy HostMemory.HostMemory)F)St)Tail Go)watch Below).
*injection E as H;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))
by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y1Z post w _ Hs Tail)as(ret& ->).
rewrite(QDW.started_skip post w ret Hs Tail);reflexivity.
*discriminate E.
Qed.
End Qcd0.

Module Qcd1.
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
Import Qef Qar QY QT Qau Qet Qly Qan QaJ Qf5 QbM Qaj QaC QaU QbEJ Qcb Quo Qrk QpW QQ QbP QR1 Qab Qai Qcg QJ Qac Qag QcOQ QwE QcOf Qcd0 Qccs QccT QeN Qaa QaR QN Qaq QkE QG Qaz QtX Qee QlF QaW Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma history_creation_dispatch_word(owns:word 64->N->Prop)base len watch root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first buf op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first owns ->owns base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
eval a Yaq=Some(ValWord(n2w op)) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
(op=240 \/op=245) ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached YA a(Yff d)e ->
Yl e=Yl a ->YIo d e ev rec) ->
Yj a ev 168=Yj a msg 152 ->YjK a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbY a tx ->
(forall spec,List.In spec tx_rows ->YfW a tx spec) ->
memory u watch=memory a watch.
Proof.
intros D start builder RA Reg Cell JL BL WL WH Fetch U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YeV a ev rec(proj1 X))as(sp&_&Lo&Hi).
pose proof RA as(hp&_&_&_&_&_&Top&_&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Top.
assert(Below:w2n watch+8<=scratchStart)by lia.
assert(Step:forall e t r,reached YA a(Yh(Yaz op))e ->
Yl e=Yl a ->evaluate(Yh(Yaz op),e)=(r,t) ->Yaf r ->
memory t watch=memory a watch/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ya3 t ev rec)).
{ intros e t r At Eq Run Flow.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yaz op)=Yff d)by(rewrite Kind;destruct d;reflexivity).
rewrite Decl in At,Run.
pose proof(Ready d e Kind At Eq)as Ctx.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site At))as Me.
pose proof(proj2(YiDn input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e At Eq))as Sender.
split.
2:{ intros ex Bad;subst r.
destruct(YiDH input ctxt s0 k lower a u e t d ev rec _ D U P Site At Body Low
Me Fr Gap Ctx Run eq_refl)as[(((St&_) &_) &_)|((v&Bad) &_)];[|discriminate Bad].
exact(proj1 St). }
refine(creation_word_exit owns base len watch root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first buf d r
D RA Reg Cell JL BL WL WH Below Journal U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender _).
intros pre rr RunP Fl.
pose proof(proj1(proj2(proj2 Layout)))as Ix.
pose proof(proj1 X)as Ex.
pose proof(proj1 Layout)as Floor.
pose proof(proj1(proj2 Layout))as Order.
pose proof Eq as Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YG6 start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.

assert(ScratchE:Yb4 e Yc8 Yc7 YG).
{ unfold Yb4;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(proj2(history_creation_setup owns base len watch input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site At Body Low Me Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))
(Yg7 a e _ _ _ _ _ owns Ea RA)Reg Cell WL WH pre rr RunP Fl))as W.
unfold Yj in W;rewrite(proj1 WORD_ADD_0)in W.
rewrite W,(f_equal memory Ea:memory e=memory a);reflexivity. }
refine(YijS op a u ev rec lower watch ltac:(cbn[List.In];intuition congruence)Fetch Ma Fr Gap
(N.le_trans _ _ _ Lo Hi)Below Body Low _ _).
- intros e t rv At Eq Run _;exact(proj1(Step e t _ At Eq Run Logic.I)).
- intros e t ex At Eq Run _;destruct(Step e t _ At Eq Run eq_refl)as(W&St).
destruct(St ex eq_refl)as(A&C&Em&_);auto.
Qed.
End Qcd1.

Module Qcd2.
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
Import Quq Qxg QfY Qdg QT Qus Qau QaJ QaX Qap Qf5 Qaj QoH QQ Qjo QaE Qxh Qcck Qccc Qe4 QdD QjM QdF Qat Qba Qav QaA Qgd Qto Qef Qfn Qar QdC QdV Qb3 Qet Qbe QbY QaF QbM QwN Qa4 QaL QbP QjZ Qkz Qai Qcu QqG Qcg QJ Qac Qag Qm7 QfT QccQ QccR QlD Qmq Qjf Qiv Q0o QlZ Qmh Qie Qia Qj1 QkC QcJ QiI Qaa QN Qaq Qas QG Qaz Qad QnI Qct Qae Qccl Qcd1 Qk0 Qjj QcOP QwE Qmc QY Qly QtX QcA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma Yijb input ctxt s0 k(head a b:state 64 HostMemory.HostMemory)Live lower(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start driver head ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower+1<=clock x ->YbR start x) ->
YmD start(lower+1) ->YAv start(lower+1) ->
YwL Live head a b lower ->
reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->(w2n op=240 \/w2n op=245) ->evaluate(YA,a)=(None,b) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
Yad a ev ->Y8 a ->
forall d e,w2n op=(if d:bool then 245 else 240) ->reached YA a(Yff d)e ->
Yl e=Yl a ->YIo d e ev rec.
Proof.
intros D start U P Root Heads Warm Cr(x&pc&Prefix&Past&On&Run&Again&Time& -> &Pc&NC)Site Fetch No Op Body ev rec Ex Fr Gap Buf Arena d e Kind Hit Eq.
assert(Writer:List.In(w2n op)Yfw)by(destruct Op as[->| ->];unfold Yfw;cbn[List.In];auto 20).
set(y:=YjJ(dec_clock x)b pc)in*.
destruct(YaN YI YV(dec_clock x))as(j&W).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YBg(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Yn _ _ _ _ _ _ Root Site)as Origin.
pose proof(YiDF input ctxt s0 k(lower+1)D U P Warm Cr head x y j Root Prefix On Run Again ltac:(lia)
(Heads x Past On ltac:(lia))W pc b op AS(NC j)N1 N2 ltac:(intros[I _];contradiction)NK Pc Origin Body eq_refl Fetch Op Arena ev rec Ex Fr Gap Buf)as Ready.
exact(proj1(proj2(Ready d e Kind Hit(Yn _ _ _ _ _ _ Origin Hit)Eq))).
Qed.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Theorem history_creation_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start driver head ->
Yb1 start lower ->YbM bs tx log bo arr floor ->
Yi4 head msg owns ->w2n(YE bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
history_creation_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Incl.
intros a b op Edge0 At Fetch No Kind E Time Origin Live Next Bound Pop Diff.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yce a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya3(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YCf a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyG start a(lower+1)M(Qau.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YkZ bs tx msg fence first pre ev).
{ destruct(classic(YsM pre ev rec tail))as[Saved|Missing].
- exact(YtT pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yt8 head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query)))as(_&Cr&Warm&_).
pose proof(Yijb input ctxt s0 k head a b L lower op D U P Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Warm Cr Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Ready.
destruct Bounds as(_&JL&BO&_).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhg pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yia start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yko pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof T as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(proj2(proj1 Live)bs tx Bs Ts)as(Fields&TxRows&_).
refine(history_creation_dispatch_word owns c len addr root stack tail l input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log msg fence first buf(w2n op)
D R(Incl c len Own)WordIn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fetch U P Site Kind E ltac:(lia)Nest Xa Arena BufA Layout
(YfT bs tx msg fence first pre a ev Eq Target)Res Ready _ _ Jname Fields TxRows).
- rewrite !Ybp;exact(f_equal panSem.Word(proj1 Child)).
- intros h0 P0.
destruct(YxN a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))
as(A&_&_&_&Ra&_).
exists aa;split;[rewrite A,(proj1 Child);apply Ybp|exact Ra].
Qed.
End History.
End Qcd2.

Module Qcd3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qc5F Qga Q8T QbV QT Qcc QkA Qan QaF Qaj QaM QbI QYo QaN QQ QbnL QaL Qcm Qab Qai Qakd Qeh Qaf QJ QaV QeW QcYl Qcf Qb7 Qcy Qaa QN QG Qaz Q0f.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yijc input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell launch launched child head tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
YdV start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n YG<=w2n bs ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ycg launch ->
YF launch child ->YjL launch child ->
YcV launch bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ycg,launch)=(Some(panSem.Return(ValWord child)),launched) ->
reached Ycg launch driver head ->
YlJ(Yc4 head) /\Yne head/\Y3Q head/\YIg head.
Proof.
intros D start U P Out To Sys Cut Run Prior Cell Cache Lo Sponge Site Active Quiet Tables Call Head.
destruct(YibF input ctxt s0 k sys fin lower bs pl rows n bo arr cell rv D Sys U P Cut Run Prior Cache Lo Sponge)
as(post&frame&rec&fee&Ready& (last&Done) &Fr&Gap&Root&Balance).
destruct(YgF _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u&fin0&Path&Launch&_&End).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Sys)as C.
pose proof(Yh0n sys u launch C Launch Site)as Eq;subst u.
rewrite Call in End;injection End as E1 E2;subst frame fin0.
pose proof(YaO _ _ _ _ Site)as Time;rewrite Run,Call in Time;cbn[snd]in Time.
pose proof(evaluate_clock _ _ _ _ Call)as T.
pose proof(YaE _ _ _ _ Ready)as Up.
pose proof(YaO _ _ _ _ Ready)as Post;rewrite Run,Done in Post;cbn[snd]in Post.
destruct(YhWd input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell post launch launch launched child head
D U P Out To Sys Cut Run Prior Cell Ready ltac:(pose proof(evaluate_clock _ _ _ _ Done);lia)Path eq_refl Site
ltac:(lia)Active Quiet Call Head)as(_&_&_&Place&Align&Fields).
destruct(Ycu _ _ _ U P)as(Un&Pn).
pose proof(Yn _ _ _ _ _ _ Sys Site)as Here.
destruct(YdAD input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log builder msg fence first
D Un Pn Here ltac:(lia)Active Tables Call)as(en&mid&ret&actual&final&value&_&Entry&Body&Visit&Eq&_).
assert(actual=head)by exact(YWM sys actual head C(Yn _ _ _ _ _ _ Site Visit)(Yn _ _ _ _ _ _ Site Head)).
subst actual.
pose proof(YeE input ctxt s0 k _ _ launch(strlit "evm_empty")D Here ltac:(cbn;auto))as Empty.
destruct(YdhF post launch en mid head child rec ret fee
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Ready))Empty(path_mapped _ _ _ _ M Here)
Fr Gap Root Balance Path Quiet Entry Body Eq)as(Single&_&credit&Pot&Max).
split;[refine(YgCx head _ Align);exists credit;split;[exact Pot|lia]|].
split;[exists child,rec;exact Single|exact(conj Place Fields)].
Qed.
End Qcd3.

Module Qcd4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QL1 Qb5 QT Qcc Qai QJ QeW Qaa QN QG Qlr.
Import words.
Import Q6V Qahk QqF QrW Qlr Qanu Qana QuS QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qcc Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbD QU QaY.

Import Qbx QjY Qaz Qdn QiB Qc1 Qb1 Qca QaV QBs Qu0 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 Qb0W QcSi QaA Ql7 Qjg QhF QBA QY Qks QvT Qbh QDQ QaH QQ QaL Qdk Qe3 Qmb Qab Qbn Qjs Qf8 QJ Qac Qag QZT Q7i QcW Qfc Qaa QN Qad Qbp QcL.
Import Base.
Import Qau Q7i QcSq QiW Qjg Qch QBA Qar QjP QY Qks Qan Qbh QDQ QaN QwM Qa8 QSH Qe3 Qmb Qaf Qcd Qfc Qas Qaz Qbi Qae QU QaG Qak QaK QaE Qat Qg7 Qyh QbZ Qbn QaV QZT Qbp QgN Qdk QvT Qjs QgH QVa QcSr QcSs QcSt QcSz QaA Ql7 QhF QT QZ QbF QaF Qaj Qiy QbI QYo QQ QaL QAn Qab Qai QbnK Qeh Q5q QJ Qac QcSj QcW Qbn8 Qb7 Qaa QN QG Qgy Qad QcL.
Import HostMemory.
Import pan_commonProps.
Import Ql7 QhF QpV Q8T Qar QY QbY QaF QaC Qa8 Qcm Qeh Qfy Qia QcT3 QcW Qcy Qb4y Qbo QgN Qfd QcT0 QcT4 QJ Qaf Qax Qao Qck Qb7 QaL QdO Qam Qag QYW QcT9 QTN QZn QNF Q4x QT9 Qdf QcM QbR QdV Qj5 Qb9 Qac Qkp QN Qaq Qas Qad Qcj Qoi Qq8 QLx QaA Qes Qmt QL1 QND QeW QG Qdw Qfe Qaa Qai Qlr Qdq Qb0V Qc8 Qah Qcc QT Qb5 QL2 Qpf QOv QNV Qd7 QbA QcL QnJ QH7 QOn Qrx Qje QQ QfJ QlG QmL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).



 
 
Lemma Yijd(s:S)bo arr pl rows n bs cell dir:
YbP s bo arr pl rows n bs cell ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->
(forall w q,YaC s w q ->forall c k,YZ q c k ->w2n c+k<=w2n arr+128) ->
YlK s dir.
Proof.
intros(_&_&Index&hp&tab&ps&rs&zs&buf&floor&D&_&Floor&Range&_)Name Low.
destruct Index as(h&log&b0&items&r&H&_&_&_&_&_&_&_&_&_&Ix&_&Above&Ready&_).
pose proof D as(P&Tab&_&_&_&Lists).
rewrite Name in Tab;injection Tab as<-.
unfold Yo in H,P;rewrite P in H;injection H as<-.
split.
- exists hp,ps,rs,zs,r;refine(conj D(conj Ix(conj Ready _))).
intros w q Live b len Read c k Seg;right;pose proof(Low w q Live c k Seg).
destruct Read as[Q|I].
+pose proof(YuU s hp dir _ _ _ floor Lists Floor b len Q);lia.
+pose proof(Yda s hp r b len Ready I);lia.
- exists hp,ps,rs,zs;split;[exact D|].
intros w q Live c k Seg ad j b len R Z;right;pose proof(Low w q Live c k Seg).
pose proof(proj2(proj2 Floor)ad j b len R Z);lia.
Qed.

 
Theorem Yije input ctxt s0 k b first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->
reached YaV b(Yh guestFn_process_unchecked_system_transaction)first ->
Yl first=Yl b ->lower<=clock first ->
forall dir,FLOOKUP(globals first)(strlit "bal_accounts")=Some(ValWord dir) ->
YlK first dir.
Proof.
intros D start U P B First Frame Time dir Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(Yhov input ctxt s0 k b first lower D B First Time U P)
as(bo&arr&pl&rows&n&bs&cell&_&_&_&_&Cat).
pose proof(proj1(proj1 Cat))as Bs.
destruct(placed_cache_at_beacon input ctxt s0 k first lower D(Yn _ _ _ _ _ _ B First)Time U P)
as(b0&hp&ws&bs0&bo0&item&At0&_&H&Hi&Bs0&Early&Work&Cache&_).
pose proof(YfG start b b0(proj1 M)B At0)as<-.
rewrite Bs in Bs0;injection Bs0 as<-.
apply(Yhcd b first dir Frame).
refine(Yijd b bo arr pl rows n bs cell dir Cat _ _).
{ change(FLOOKUP(globals(Yl first))(strlit "bal_accounts")=Some(ValWord dir))in Name;rewrite Frame in Name;exact Name. }
assert(Low:w2n bs<=w2n arr+128).
{ pose proof Cat as(_&_&_&h&tab&ps&rs&zs&buf&floor&_&_&_&_&_&Key&_).
destruct(Yeew input ctxt s0 k first lower D(Yn _ _ _ _ _ _ B First)Time U P)
as(b2&f2&bo2&B2&R2&_& (bs2&_&_&_&_&_&Bs2&_&_&Lo&_) &_).
pose proof(YfG start b b2(proj1 M)B B2)as<-.
pose proof(Yak _ _(proj1 Qc8.block_pointer_after_init)YaV b _ f2
(proj1(path_mapped _ _ _ _ M B))ltac:(vm_compute;reflexivity)R2)as(_&Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as<-;lia. }
intros w q(h&P1&_&_&_&W& (_&Ptr) &_&_&R)c k0 Seg.
destruct Cache as(W0& (_&Ptr0) &_&_&R0).
rewrite W0 in W;injection W as<-.
assert(Eq:q=item).
{ refine(Ya7 b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;pose proof(Early c k0 Seg);lia.
Qed.

Corollary Yijf input ctxt s0 k b first lower dir:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->
reached YaV b(Yh guestFn_process_unchecked_system_transaction)first ->
Yl first=Yl b ->lower<=clock first ->
FLOOKUP(globals first)(strlit "bal_accounts")=Some(ValWord dir) ->
Yh8 first(YcW(YhV first)).
Proof.
intros D start U P B First Frame Time Name.
destruct(Yije input ctxt s0 k b first lower D U P B First Frame Time dir Name)as(R&Z).
exact(YhdA first dir R Z).
Qed.
End Qcd4.

Module Q7c.
Import QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Parameters.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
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
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma Yijg ev i:YH ev ->i=32 \/i=64 \/i=192 \/i=112 ->YLE ev(ev+n2w i)%w.
Proof.
intros(_&Hi&_)I;change scratchEnd with 2965299200 in Hi.
assert(Off:forall j,j<=240 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia|rewrite Off by lia;lia].
Qed.

Lemma Yijh {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\(forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj t ev i=Yj s ev i)) \/
exists u last,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj u ev i=Yj s ev i) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yh0 body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj z ev i=Yj s ev i).
{ intros i I;pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y1q s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact(Yijg ev i Fr I). }
assert(Se:YcH(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YVm body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(YgV o z t ev rec Ft Iz)|intros i I;unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact(Slot i I)]].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(YgV o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma Yiji {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->
exists u last,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj u ev i=Yj s ev i) /\
Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Ym7 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdFc(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj z ev i=Yj s ev i).
{ intros i I;apply Mem;left;pose proof(proj2(Yijg ev i Fr I));lia. }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
assert(Iz:qbb o ev rec z).
{ apply(YfzK s z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|split;[exact Slot|split;[exact(Yffv s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(YgV o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma Yijj {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\(forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj t ev i=Yj s ev i)) \/
exists u last w,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj u ev i=Yj s ev i) /\
locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(YiAv o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj z ev i=Yj s ev i).
{ intros i I;refine(reader_invocation body start(fun u=>Yj u ev i=Yj s ev i)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold Yj;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(proj1(proj2(YRU o z t ev rec bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))|intros i I;unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact(Slot i I)]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaeb _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
assert(Mu:mapped u).
{ assert(Bind:YxA s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YRl _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YRU o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj eq_refl(conj Tail Ft)))] ]].
Qed.

Lemma Yijk {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c:
mapped s ->Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(Yxz,s)=(None,t) ->
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct N as(Fr&_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc1 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
intros cell HiCell;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
exact(YgG4 en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(YhG s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.

Theorem Yijl input ctxt s0 k fb T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq Yj1(panLang.Seq Yxz(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YtO 3)T=true ->
reached QG.entry_call start fb h ->
Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ydy h ev ->YhB h t ev rec.
Proof.
intros D start Shape Ct Root Bh U P Run Good Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:YhB h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(Yijh _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done&K)|(u1&l1&S1&M1&B1&K1&R1&F1)].
{ exact(YpN h h t ev rec Mh(proj1(proj1 Done)) (fun i I=>K i ltac:(tauto))). }
apply(YmL h l1 t ev rec(f_equal(@Yy _)F1)).
pose proof(YpN h h u1 ev rec Mh(proj1(proj1(proj1(proj2 B1)))) (fun i I=>K1 i ltac:(tauto)))as G1.
destruct(Yiji _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&K2&A2&_&R2&F2).
apply(YmL h l2 l1 ev rec(f_equal(@Yy _)F2)).
pose proof(YpN h u1 u2 ev rec G1(proj1(proj1(proj1(proj2 B2)))) (fun i I=>K2 i ltac:(tauto)))as G2.
destruct(Yijj _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done&K)|(u3&l3&c&S3&M3&B3&K3&Loc3&R3&F3)].
{ exact(YpN h u2 l2 ev rec G2(proj1(proj1 Done)) (fun i I=>K i ltac:(tauto))). }
apply(YmL h l3 l2 ev rec(f_equal(@Yy _)F3)).
pose proof(YpN h u2 u3 ev rec G2(proj1(proj1(proj1(proj2 B3)))) (fun i I=>K3 i ltac:(tauto)))as G3.
pose proof(eq_trans(K3 112 ltac:(tauto))(eq_trans(K2 112 ltac:(tauto))(K1 112 ltac:(tauto))))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Fee:Yef(effect_function YtO 2)Yj1=true)by(vm_compute;reflexivity).
assert(Ch:Yef(effect_function YcH 2)Yj1=true/\
keeps_local(strlit "addr")Yj1=true/\keeps_local(strlit "c")Yj1=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YF7 h u3 l3 ev rec G3(YC9 Yj1 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1 G3)E Lf)). }
destruct(YiB2 u3 u4 h ev rec Yj1 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&_).
pose proof(YF7 h u3 u4 ev rec G3(YC9 Yj1 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1 G3)E Logic.I))as G4.
pose proof(YqG Yj1 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Yj1 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Yj1,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(Yj1,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
destruct(YiB3 u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&_).
pose proof(Yijk u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:YhB h u5 ev rec).
{ apply(YpN h u4 u5 ev rec G4(proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;pose proof(proj1 Fr)as Pf0;change(w2n Yz)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YmL h last l3 ev rec(f_equal(@Yy _)Ft)).
pose proof(YgV h u5 en ev rec eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yd5 en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yz)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfzZ input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:YhB h z ev rec).
{ apply(YpN h en z ev rec(YmL h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold Yj.
exact(Y2W input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(rewrite Slot by exact I;lia)ltac:(rewrite Slot by exact I;lia)U P Body ltac:(lia)). }
pose proof(YmL h z u6 ev rec eq_refl Z)as G6.
exact(YF7 h u6 last ev rec G6(YC9 T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.

Theorem Yijm(op:account_operation)input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->(op=ReadBalance \/op=ReadHash) ->
eval s Yaq=Some(ValWord(YRg op)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->
Yay s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->
YRf s ev rec ->Ydy s ev ->
Ydw s t ev rec/\Ydy t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap Head Al.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
split.
{ destruct Which as[->| ->].
- exact(proj1(YiB6 input ctxt s0 k lower s t ev rec 49 D U P Root(or_introl eq_refl)Fetch Run Low St Pb Fr Gap Head)).
- exact(proj1(YiB6 input ctxt s0 k lower s t ev rec 63 D U P Root(or_intror eq_refl)Fetch Run Low St Pb Fr Gap Head)). }
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&LF&LH).
assert(Route:exists cost,Ygc(YRg op)dispatcher=Some(cost,Some(Yld(Yemj op))))by(destruct op;vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(Yemj op)=Some([],(Yh(YgG8 op),One)))by(destruct op;vm_compute;reflexivity).
pose proof(YUK _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(Ya0 s(YRg op))))in*.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Site.
assert(Bh:Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YRU h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj LF LH)))).
intros q _;reflexivity. }
assert(Action:forall z r,evaluate(dispatcher,Ya0 s(YRg op))=(r,z) ->Yaf r ->YhB s z ev rec).
{ intros z r Step Good.
refine(YyN(Ya0 s(YRg op))z _ _ _
(fun x=>YhB s x ev rec)r Route
(Yxk _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq C;exact(YmL s x y ev rec Eq C).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Run Body)).
destruct Which as[->| ->].
+exact(Yijl input ctxt s0 k _ YCl h y o lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape(proj1 account_tail_meter_checks)Site Bh U P Body Flow Time Al).
+exact(Yijl input ctxt s0 k _ QjA.hash_tail h y o lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape(proj2 account_tail_meter_checks)Site Bh U P Body Flow Time Al). }
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap Action Run)as((_&A) &B).
exact(conj A B).
Qed.
End Q7c.

Module Qw1.
Import QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import Parameters.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics Parameters.
Import Qjk QfY Qn2 QkR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition Y1F(start:state 64 HostMemory.HostMemory)lower
(Kind:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->N->Prop):=
forall head x y,reached QG.entry_call start driver head ->
QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<clock y ->YqX head(clock y) ->YbR start x ->Y8 x ->
forall base credit,YCE x base credit ->credit<=30000002 ->
forall j,source_work YI YV(dec_clock x)=Some j ->
Kind(dec_clock x)y j ->YBs y base/\YEx x y credit.

Definition Yxb v(s t:state 64 HostMemory.HostMemory)j:=
~YbS s t j/\exists pc(b:word 8),w2n b=v/\
eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
~Yuc s b/\~YtV s b.

Theorem Yijn start lower:
Y1F start lower(fun s t j=>YbS s t j) ->
(forall v,List.In v Yfw ->Y1F start lower(Yxb v)) ->
YiRt start lower.
Proof.
intros Clean Writers head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work Pending.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In)].
- exact(Clean head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work Done).
- apply(Writers(w2n b)In head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work).
split;[exact NC|exists pc,b;auto 8].
Qed.
End Qw1.

Module Q5o.
Import QmG Q99 QEk Qb9z Qb9w QzA QAw Q9f Qm0 QfN Qn5 QRG Q2e QPV Qy0 QsJ QiP QUL Q9K Q4n QeN Qy8 QbQf Qba Qgn QLD Qbi QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa QOQ Q75 QdP QhT QpP Qxw QRM QQz QGX QEz Qoy QaC QkU Qar QaH QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP Qi3 Qjq.
Import QcW ProtectedGlobal.
Import QdB Qf4 Qkr QkD QdL Qe2 Qa8 QeZ Qlu Qj7 Qd4.
Import Qui Qgl QjR QkW QkF Qa3 Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU Qc0 QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QqL Qbu QdZ Qsc.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW QbAX Q78 Q9e Qh7 QMu QhT QRb Qqx.

Import QbQS QQF Qzj QPh Qxp QAA.


Import QOe QSR QC0 QDz Qpt QjB Qrj Qxx Qm0 QyU QBj QpO Qcg Qpe QcX Qd8 Qqg QcD QbK QQ5 Q29 QwB QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj QI6 QIy Qp8 QKb Qgq Qyi Qul Qpc QKB QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QjV.

Import Qcb Qpc QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE QaA QbG Qcl Qbs Qbj QaR Qb9 QLV QJG QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP QOQ Qbp Qhz QGi QBl QkD Q5G Qkr Qgl QGX QdL QbU QdQ Qi3 Qjq.


Import Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 QeV QhL QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QqL QdZ Qsc QlW QyN QyS QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD ProtectedGlobal.
Import QaO QWp QIg QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT.

Import Qde Qcn QrV Qau.



Import Q8g QRn Qbh QOt QHJ Q5u Q6J QbLy QbK4 QbQi QXJ QbQk QaV QbQl QbQn Q29 QuU Qnm Qdn QbC QpG Qqc Qah Qce QkB QQa QyA QaJs Qjv.

Import QlQ.

Import Qvg.

Import QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI QxO Qgu QEW QOa QbF.

Import Qpt QcZ Qbu QbX Qrg QDk Qkn QSx QCI QadJ Qji QbI Qay Qdh QaD QbL QeZ Qd1 QnV Qep Qps Qy8 QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe QY6 QlH QqE Qwe QBF Qaf QaMd Qxx QbQo QN5 QWN QbY Qbi Qba QaP QaG QqA QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 QL0 Quj Qda QLS Qj6 Q0m QcO Qcm QiN QAY Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import Parameters.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics Parameters.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import Qbrl Qw1 QkR.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 



 
Lemma Yijo {F}(s:state 64 F)parent P:
YH parent ->YiX s parent P ->YiX s parent(Yh8o parent).
Proof.
intros(_&Roof&_)(l&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Below&_).
change(w2n parent+280<=2965299200)in Roof.
exists l,data,count,cap;repeat(split;[assumption|]).
intros a A Cell.
assert(High:w2n parent<=w2n a)
by(destruct A as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct Cell as[(i&I& ->)|Span];[|lia].
rewrite Yq in High by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
Qed.

Lemma Yijp {F}(s t:state 64 F)parent child hp P:
mapped s ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->Ya s(strlit "child")child ->
Yo s hp ->w2n hp<=scratchStart ->YiX s parent P ->YuL s(Yh8o parent) ->
evaluate(Ydd,s)=(None,t) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros M Fr Gap Ev Ch Hp Hi Log Union Run.
pose proof Fr as(Low&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Where:forall a,Yh8o parent a ->w2n parent<=w2n a/\w2n a<>w2n parent+96).
{ intros a[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yh8p s t parent child hp M Fr Gap Ev Ch Hp Hi _(or_introl eq_refl)_(Yijo s parent P Fr Log)Union Run).
- intros a A;right;specialize(Where a A);lia.
- intros a A Eq;specialize(Where a A);subst a.
rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Q5o.

Module Q6B.
Import QayX QaMf Q87 QTG QWN QWx QTp QakF QRK QOe QwB QQ5 QQF QC0 QDz QvX Qrj Qxx QyU QBj QpO Qcg Qpe Qd8 QSR QhE Q93 QDO QS2 Qcp Qas Qkk Qsk Qwk QmG Q99 QEk Qb9z Qb9w QzA QAw Q9f Qm0 QfN Qn5 QRG Q2e QPV Qy0 QsJ QiP QUL Q9K Q4n QeN Qy8 QbQf Qba Qgn QLD Qbi QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa QOQ Q75 QdP QhT QpP Qxw QRM QQz QGX QEz Qoy QaC QkU Qar QaH QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP Qi3 Qjq.
Import QcW ProtectedGlobal.
Import QdB Qf4 Qkr QkD QdL Qe2 Qa8 QeZ Qlu Qj7 Qd4.
Import Qui Qgl QjR QkW QkF Qa3 Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU Qc0 QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QqL Qbu QdZ Qsc.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW QbAX Q78 Q9e Qh7 QMu QhT QRb Qqx.

Import QbQS QQF Qzj QPh Qxp QAA.


Import QOe QSR QC0 QDz Qpt QjB Qrj Qxx Qm0 QyU QBj QpO Qcg Qpe QcX Qd8 Qqg QcD QbK QQ5 Q29 QwB QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj QI6 QIy Qp8 QKb Qgq Qyi Qul Qpc QKB QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QjV.

Import Qcb Qpc QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE QaA QbG Qcl Qbs Qbj QaR Qb9 QLV QJG QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP QOQ Qbp Qhz QGi QBl QkD Q5G Qkr Qgl QGX QdL QbU QdQ Qi3 Qjq.


Import Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 QeV QhL QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QqL QdZ Qsc QlW QyN QyS QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD ProtectedGlobal.
Import QaO QWp QIg QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT.

Import Qde Qcn QrV Qau.



Import Q8g QRn Qbh QOt QHJ Q5u Q6J QbLy QbK4 QbQi QXJ QbQk QaV QbQl QbQn Q29 QuU Qnm Qdn QbC QpG Qqc Qah Qce QkB QQa QyA QaJs Qjv.

Import QlQ.

Import Qvg.

Import QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI QxO Qgu QEW QOa QbF.

Import Qpt QcZ Qbu QbX Qrg QDk Qkn QSx QCI QadJ Qji QbI Qay Qdh QaD QbL QeZ Qd1 QnV Qep Qps Qy8 QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe QY6 QlH QqE Qwe QBF Qaf QaMd Qxx QbQo QN5 QWN QbY Qbi Qba QaP QaG QqA QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 QL0 Quj Qda QLS Qj6 Q0m QcO Qcm QiN QAY Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import Parameters.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics Parameters.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import Qbrl Qw1 QkR Q5o.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Lemma Yijq {F}(s t:state 64 F)child p:
mapped s ->Ya s(strlit "child")child ->YH child ->YH p ->w2n child<=w2n p ->
YpF s child ->evaluate(YhR,s)=(None,t) ->
forall i,i<=280 ->Yj t p i=Yj s p i.
Proof.
intros M Ch Fc Fp Le Ready E i Small.
destruct(YaN YI YhR s)as(k&W).
destruct Ready as[(A&B)|(hp&a&b& (Ac&St&A20&S52&AR&SR&Away&_) &Floor)].
- destruct(YeYj s t child k M Ch A B E W)as(_&Mem&_).
unfold Yj;apply Mem.
- pose proof Fc as(_&RoofC&_);change(w2n child+280<=2965299200)in RoofC.
destruct(YeYl s t child hp a b k M Ch Floor ltac:(change(dimword 64)with 18446744073709551616;lia)
Ac St A20 S52 AR SR Away E W)as(_&_&_&Write).
unfold Yj;apply Write;intros[In|In];
[apply(YeYm s hp a AR)in In|apply(YeYm s hp b SR)in In];
rewrite(frame_offset p i Fp Small)in In;lia.
Qed.

 
Lemma Yijr {F}(s t:state 64 F)parent hp ew:
mapped s ->YF s parent ->YH parent ->Yj s parent 216=panSem.Word(n2w 0) ->
Yo s hp ->w2n hp<=scratchStart ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(YoF,s)=(None,t) ->
forall i,i<=280 ->~List.In i[144;152;216] ->Yj t parent i=Yj s parent i.
Proof.
intros M Ev Fr R216 Hp Hpl Emp E i Small Out.
assert(Away:forall j,List.In j[144;152;216] ->(parent+n2w i)%w<>(parent+n2w j)%w).
{ intros j J;apply YfTT;[exact Fr|exact Small|cbn in J;lia|intro Eq;subst j;exact(Out J)]. }
unfold Yj.
destruct(Ydgo s t M E)as(nv&N&Bound).
destruct(decide(nv=n2w 0))as[->|NZ].
- destruct(YcMq s t parent ew(proj1 M)N Ev Emp E)as(_&Keep);exact(Keep _ Away).
- pose proof Fr as(Low&Roof&_);change(w2n parent+280<=2965299200)in Roof.
pose proof(YSg s parent 216(n2w 0)M Fr Ev ltac:(cbn;auto)R216)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n nv).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n nv)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n nv),Z;reflexivity|lia]. }
assert(Fit:w2n nv+32<dimword 64)by(change(w2n nv<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydg5 s t parent hp nv(n2w 0)(proj1 M)Ev Hp ltac:(change(w2n Yz)with scratchStart;lia)
ltac:(change(w2n Yz)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)N Cap Pos Fit E)
as(_&Span&_&_&_&Keep).
apply Keep;[right;rewrite(frame_offset parent i Fr Small);change(w2n Yz)with scratchStart in Span;lia|exact Away].
Qed.
End Q6B.

Module Qcd5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qah Qce Qbw QdP QagK Qax QaU Qbq Qag Qac QJ Qaf QG QQ QN QT Qaa Qao QcR Qam Qbm QU Qab QaJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QaqN Quh Qcx QhB QaX QaqP QadP QadO QjB QaY QvN Qpt QbH QY QaD Qbi Qpe QaJ Qb4 Qak.
Import asm.
Import lemmas.
Import QaNb QKd QOt Qap Qwg.
Local Definition Yijs:=match Yh guestFn_create_finish with
|Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Local Definition Yijt(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "stored_code") &&bool_decide(f=strlit "alloc")
|_=>false end.
Local Definition Yiju:=[seq_second;binding_tail;seq_second;seq_second].
Local Example size_route:unique_route Yiju Yijt Yijs YDy.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yijv {F}(start c:state 64 F):
code start=Yi ->reached QG.entry_call start YDy c ->
exists n,Ya c(strlit "n")n/\w2n n<=65536.
Proof.
intros C At;destruct(YeF _ _ _ _ start c size_route C At)
as(x&Hit&q1&a& [= <-] &E1&q2&b& [= <-] &E2&q3&d& [= <-] &E3&q4&e& [= <-] &E4&_& ->).
destruct(seq_child_cases _ _ _ _ _ E1)as[(Bad&_)|(_&Gate)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E3)as[(Bad&_)|(_&Reg)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad&_)|(_&Bank)];[discriminate Bad|].
rewrite evaluate_eqn in Gate;cbn[evaluate_body eval]in Gate.
destruct(FLOOKUP(locals x)(strlit "n"))as[[[n]| |]|]eqn:Nx;try discriminate Gate.
cbn[ValWord word_cmp]in Gate;rewrite word_lo_w2n in Gate;change(w2n(n2w 65536:word 64))with 65536 in Gate.
destruct(N.ltb_spec 65536(w2n n))as[Large|Small].
{ cbn iota in Gate;rewrite(evaluate_eqn(Raise _ _))in Gate;cbn[evaluate_body eval]in Gate;destruct(FLOOKUP _ _)in Gate;try destruct(_&&_)%bool in Gate;discriminate Gate. }
cbn iota in Gate;rewrite(evaluate_eqn panLang.Skip)in Gate;injection Gate as<-.
exists n;split;[|exact Small].
unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ylt(strlit "n")q eq_refl _ _ _ Bank I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ylt(strlit "n")q eq_refl _ _ _ Reg I)end.
assert(Cx:code x=Yi)by exact(YP _ _ C _ _ Hit).
destruct(YcSh _ _ _ _ _ _ _ _ E2)as[(ls&rt&Entry&_)|(body&ls&rt&value&returned&Entry&Exec&_& ->)].
- exfalso;pose proof(Yeey _ _ _ _ _ _ Cx Entry)as Wrong;vm_compute in Wrong;discriminate.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx.
Qed.
End Qcd5.

Module Qcd6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF QZ Qap Qae Qbp Qad QJ QQ QG QN QT Qbu QCk Qrq QGY.
Import QbQK QbQN QOt QNR Qbw Qag Qbg QaU QbQO Qab Qaa QbU Qbq QQu ProtectedGlobal Qg7 Qa3 QcR.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Local Definition deposit_leaf(p:prog 64):=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc") &&bool_decide(p=YDy)|_=>false end
||arithmetic_read_only(arithmetic_reader 5)p.
Local Definition deposit_fn f:=YoY f||arithmetic_reader 5 f.
Local Example deposit_checked:QdP.YeR deposit_leaf deposit_fn body=true.
Proof. vm_compute;match goal with|-context[?d(?l= ?r)]=>destruct(d(l=r));[reflexivity|congruence]end. Qed.
Local Example install_keeps_ev:call_global_check(strlit "ev")(enabled Yg8H)YDy=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
End Qcd6.

Module Qcd7.
Import QayX QaMf Q87 QTG QWN QWx QTp QakF QRK QOe QwB QQ5 QQF QC0 QDz QvX Qrj Qxx QyU QBj QpO Qcg Qpe Qd8 QSR QhE Q93 QDO QS2 Qcp Qas Qkk Qsk Qwk QmG Q99 QEk Qb9z Qb9w QzA QAw Q9f Qm0 QfN Qn5 QRG Q2e QPV Qy0 QsJ QiP QUL Q9K Q4n QeN Qy8 QbQf Qba Qgn QLD Qbi QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa QOQ Q75 QdP QhT QpP Qxw QRM QQz QGX QEz Qoy QaC QkU Qar QaH QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP Qi3 Qjq.
Import QcW ProtectedGlobal.
Import QdB Qf4 Qkr QkD QdL Qe2 Qa8 QeZ Qlu Qj7 Qd4.
Import Qui Qgl QjR QkW QkF Qa3 Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU Qc0 QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QqL Qbu QdZ Qsc.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW QbAX Q78 Q9e Qh7 QMu QhT QRb Qqx.

Import QbQS QQF Qzj QPh Qxp QAA.


Import QOe QSR QC0 QDz Qpt QjB Qrj Qxx Qm0 QyU QBj QpO Qcg Qpe QcX Qd8 Qqg QcD QbK QQ5 Q29 QwB QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj QI6 QIy Qp8 QKb Qgq Qyi Qul Qpc QKB QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QjV.

Import Qcb Qpc QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE QaA QbG Qcl Qbs Qbj QaR Qb9 QLV QJG QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP QOQ Qbp Qhz QGi QBl QkD Q5G Qkr Qgl QGX QdL QbU QdQ Qi3 Qjq.


Import Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 QeV QhL QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QqL QdZ Qsc QlW QyN QyS QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD ProtectedGlobal.
Import QaO QWp QIg QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT.

Import Qde Qcn QrV Qau.



Import Q8g QRn Qbh QOt QHJ Q5u Q6J QbLy QbK4 QbQi QXJ QbQk QaV QbQl QbQn Q29 QuU Qnm Qdn QbC QpG Qqc Qah Qce QkB QQa QyA QaJs Qjv.

Import QlQ.

Import Qvg.

Import QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI QxO Qgu QEW QOa QbF.

Import Qpt QcZ Qbu QbX Qrg QDk Qkn QSx QCI QadJ Qji QbI Qay Qdh QaD QbL QeZ Qd1 QnV Qep Qps Qy8 QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe QY6 QlH QqE Qwe QBF Qaf QaMd Qxx QbQo QN5 QWN QbY Qbi Qba QaP QaG QqA QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 QL0 Quj Qda QLS Qj6 Q0m QcO Qcm QiN QAY Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qeo Qpm Qe2 Qnk QcA QcH Qn5 QgL QaU Qbq Q6P Qsu QpW Qsz QeF QeI Qgr Qbo QaI Qmc QkE Qas Qcp Qae QWR Qjl Qfb QjA Qap Qkb QdX QbT Qkz Q1p QGL QIQ QVN QMM Q3y QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT Qtj.

Import Qtt.

Import QU Qar QG QN QaL QJ QaX Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF Qba Qqj Qfv Qse Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qnp Qga Qhl Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import Qbrl Qw1 QkR Q5o.
Import Parameters.
Import SourceSemantics.
Import Qeo Qgl QvX QaU Qa1 QWN Qxx QdL Qd4 QJ Qy3 QbDZ Qkr QbbO QvS Qbrl QbNi Q99 QUs Qm0 QfN QUL Qcg QeN Q87 QbbN QbrY QbrZ Qbfr QbiB Q83 Qbi9 Qar Qb8 QFZ QY QT QyU QU2 QU QBj QZ Qap QaF QbM Qn5 Qpd QQ Qrj QaE QN Qat Qba Qgn QLD QUD QRh Qcp QBM QRG QhE Qac.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qbrl QbrZ Q83 Qbi9 Q99 Qar QY QyU QU QBj QvX Qm0 Qap QfN Qn5 QRG QQ Qxx Qb9q QUL QeN QN Qgn Q87 Qbro QbbN QUs Qba.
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
Import QFZ QY QT QU QZ Qap QaF QQ Qrj QN Qba Qgn QFR Qa6.
Import asm.
Import alignment.
Import Q5o Q6B.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition Yijw(s:S)parent prev:=
Ya3 s parent prev/\Yk8 s parent prev/\Yj s parent 216=panSem.Word(n2w 0) /\
exists hp,Yo s hp/\w2n hp<=scratchStart.

Lemma Yijx(s t:S)parent prev:
YTd s t ->(forall i,List.In i[8;16;216;232] ->Yj t parent i=Yj s parent i) ->
(exists hp,Yo t hp/\w2n hp<=scratchStart) ->Yijw s parent prev ->Yijw t parent prev.
Proof.
intros K Cells Heap((Ev&Cur& (ew&Emp) & (base&sp&cap&fp&top&B&H&C&Size&Lim&Low&Gap&T&Fp&Rest)) &Bank&Zero&_).
split;[split;[exact(YHP s t parent K Ev)|split;[|split]]|split;[|split;[rewrite Cells by(cbn;tauto);exact Zero|exact Heap]]].
- rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur.
- exists ew;exact(YfTo s t ew K Emp).
- exists base,sp,cap,fp,top;rewrite !Cells by(cbn;tauto).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto)).
exact(conj B(conj H(conj C(conj Size(conj Lim(conj Low(conj Gap(conj T(conj Fp Rest))))))))).
- refine(Yzf s t parent prev _ Bank).
intros i I;apply Cells;cbn in I|-*;tauto.
Qed.

Lemma Yijy(s t:S)ev rec r:
mapped s ->YH ev ->YF s ev ->Ygq s ev ->Yk8 s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
forall i,i<=280 ->i<>16 ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest)
(Fit&Side)Width Run Flow i Small Other.
unfold Yiq,Ybi in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold Yj;apply(YYb s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia)Width Run).
+unfold Ylw;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YO3 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.

Lemma Yijz(s t:S)args ev rec r:
mapped s ->YH ev ->Ya3 s ev rec ->Yk8 s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,i<=280 ->i<>16 ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YCU s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(Yijy en z ev rec _ M Fr Ev Stack Bank Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(Yijy en z ev rec _ M Fr Ev Stack Bank Width Body eq_refl).
Qed.

Theorem Yik0(s t:S)p parent prev r:
(p=YzQ \/p=Yt3) ->mapped s ->YH parent ->Yijw s parent prev ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,i<=280 ->~List.In i[16;144;152;216] ->Yj t parent i=Yj s parent i.
Proof.
intros Q M Fr Ready Run Flow i Small Out.
assert(Shape:p=Seq YoF(Yza p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Ypr YoF(Yza p)s t r ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&Data&Push).
pose proof Ready as((Ev&Cur& (ew&Emp) &Stack) &Bank&Zero& (hp&Hp&Hi)).
pose proof(Yijr s u parent hp ew M Ev Fr Zero Hp Hi Emp Data)as Keep.
pose proof(pre_keys YoF s u None(proj1 M)ltac:(cbn;tauto)Data)as K.
assert(Su:Ya3 u parent prev/\Yk8 u parent prev).
{ split.
- split;[exact(YHP s u parent K Ev)|split;[rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur|split;[exists ew;exact(YfTo s u ew K Emp)|]]].
destruct Stack as(base&sp&cap&fp&top&Rest);exists base,sp,cap,fp,top.
rewrite !Keep by(first[lia|cbn;lia]).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto));exact Rest.
- refine(Yzf s u parent prev _ Bank).
intros j J;apply Keep;cbn in J|-*;lia. }
transitivity(Yj u parent i);[|apply Keep;[exact Small|cbn in Out|-*;tauto]].
pose proof(YQ _ _ _ _ Data M)as Mu.
destruct Q as[->| ->];
[change(evaluate(discard "stack_push"[YXD 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YXD 1],u)=(r,t))in Push];
exact(Yijz u t _ parent prev r Mu Fr(proj1 Su)(proj2 Su)Push Flow i Small(fun Eq=>Out(or_introl(eq_sym Eq)))).
Qed.

Lemma Yik1 {F}(s t:state 64 F)p:
(forall i,List.In i[64;192] ->Yj t p i=Yj s p i) ->spendable t p=spendable s p.
Proof. intro H;unfold spendable,Ybi;rewrite !H by(cbn;tauto);reflexivity. Qed.

Theorem Yik2(s t:S)child parent prev r:
mapped s ->Ya s(strlit "child")child ->YH child ->YH parent ->w2n child+280<=w2n parent ->
Yijw s parent prev ->YpF s child ->
evaluate(Yjx,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
spendable t parent<=spendable s parent+spendable s child/\
forall i,List.In i[24;32;40] ->Yj t parent i=Yj s parent i.
Proof.
intros M Ch Fc Fr Gap Ready Roll Run Flow;rewrite failed_message_code in Run.
destruct(Ypr YhR _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Back&After).
pose proof(YQ _ _ _ _ Back M)as Ma.
destruct(Ypr YUj _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Ypr Ypu _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YQ _ _ _ _ Account Ma)as Mc.
pose proof(Yijq s a child parent M Ch Fc Fr ltac:(lia)Roll Back)as KeepP.
pose proof(Yijq s a child child M Ch Fc Fc ltac:(lia)Roll Back)as KeepC.
pose proof(pre_keys YhR s a None(proj1 M)ltac:(cbn;tauto)Back)as Ka.
pose proof(pre_keys YnE a c None(proj1 Ma)ltac:(cbn;tauto)Account)as Kc.
pose proof(proj1(proj1 Ready))as Act.
pose proof(YHP s a parent Ka Act)as Aa.
assert(KeepA:forall i,i<=280 ->~List.In i accounting_slots ->Yj c parent i=Yj a parent i).
{ intros i Small Out;unfold Yj;apply(YLr a c parent None(proj1 Ma)Aa Account).
intros j J;apply YfTT;[exact Fr|exact Small|cbn in J;lia|intro Eq;subst j;exact(Out J)]. }
assert(Rc:Yijw c parent prev).
{ refine(Yijx s c parent prev(YfTn s a c Ka Kc)_ _ Ready).
- intros i I;rewrite KeepA,KeepP by(cbn in I|-*;lia);reflexivity.
- destruct Ready as(_&_&_& (hp&Hp&Hi));exists hp;split;[|exact Hi].
unfold Yo in*;rewrite(YfTm YnE a c None(proj1 Ma)(or_intror eq_refl)Account),
(YfTm YhR s a None(proj1 M)(or_introl eq_refl)Back);exact Hp. }
pose proof(Yik0 c t YzQ parent prev r(or_introl eq_refl)Mc Fr Rc End Flow)as KeepT.
assert(Na:Ya a(strlit "child")child).
{ assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp s a _ _(Var Local(strlit "child"))child _ Fn Ch Back)as(ret&last&Body& ->);exact Ch. }
split.
- pose proof(Yh8M a b c parent child Ma Fr Aa Na Gap Merge Refund)as H.
rewrite(Yik1 s a parent)in H by(intros i I;apply KeepP;cbn in I;lia).
rewrite(Yik1 s a child)in H by(intros i I;apply KeepC;cbn in I;lia).
rewrite(Yik1 c t parent)by(intros i I;apply KeepT;cbn in I|-*;lia);exact H.
- intros i I;rewrite KeepT,KeepA,KeepP by(cbn in I|-*;lia);reflexivity.
Qed.

 
Definition Yik3(s:S)parent P:=
YiX s parent P/\YuL s(Yh8o parent) /\
forall a,evaluate(Ydd,s)=(None,a) ->
parent_fields s a parent/\exists hp,Yo a hp/\w2n hp<=scratchStart.

Lemma Yik4(s c:S)child parent prev P:
mapped s ->Ya s(strlit "child")child ->YH parent ->w2n child+280<=w2n parent ->
Yijw s parent prev ->Yik3 s parent P ->evaluate(Ydd,s)=(None,c) ->
mapped c/\Yijw c parent prev/\spendable c parent<=spendable s parent+spendable s child/\
forall i,List.In i[24;32;40] ->Yj c parent i=Yj s parent i.
Proof.
intros M Ch Fr Gap Ready(Log&Union&Fields)Run.
destruct(Fields c Run)as(Keep&Heap).
pose proof Ready as((Act&_) &_&_& (hp&Hp&Hi)).
split;[exact(YQ _ _ _ _ Run M)|split;[|split]].
- refine(Yijx s c parent prev(pre_keys Ydd s c None(proj1 M)ltac:(cbn;tauto)Run)_ Heap Ready).
intros i I;apply Keep;unfold Yz3;cbn in I|-*;tauto.
- exact(Yijp s c parent child hp P M Fr Gap Act Ch Hp Hi Log Union Run).
- intros i I;apply Keep;unfold Yz3;cbn in I|-*;tauto.
Qed.

Theorem Yik5(s t:S)child parent prev P r:
mapped s ->Ya s(strlit "child")child ->YH parent ->w2n child+280<=w2n parent ->
Yijw s parent prev ->Yik3 s parent P ->
evaluate(Yk0,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
spendable t parent<=spendable s parent+spendable s child/\
forall i,List.In i[24;32;40] ->Yj t parent i=Yj s parent i.
Proof.
intros M Ch Fr Gap Ready Site Run Flow;unfold Yk0 in Run.
destruct(Ypr Ydd Yt3 _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)Run Flow)as(c&Merge&Tail).
destruct(Yik4 s c child parent prev P M Ch Fr Gap Ready Site Merge)as(Mc&Rc&Pay&Buf).
pose proof(Yik0 c t Yt3 parent prev r(or_intror eq_refl)Mc Fr Rc Tail Flow)as Keep.
split.
- rewrite(Yik1 c t parent)by(intros i I;apply Keep;cbn in I|-*;lia);exact Pay.
- intros i I;rewrite Keep by(cbn in I|-*;lia);exact(Buf i I).
Qed.
End Qcd7.

Module Qcd8.
Import QmG Q99 QEk Qb9z Qb9w QzA QAw Q9f Qm0 QfN Qn5 QRG Q2e QPV Qy0 QsJ QiP QUL Q9K Q4n QeN Qy8 QbQf Qba Qgn QLD Qbi QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa QOQ Q75 QdP QG QhT QpP Qxw QRM QQz QGX QEz Qoy QaC QkU Qar QaH QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP QT QN QU Qbm QdQ Qi3 Qap QaF Qjq QaL QaX QJ Qac.
Import QaA QcW QQ ProtectedGlobal.
Import QdB Qf4 Qkr QkD QdL QY QZ QeF Qe2 Qa8 Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qj7 Qd4.
Import Qui Qgl QjR QkW QkF Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaB QqL Qbu QdZ Qsc.
Import QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW QbAX Q78 Q9e Qh7 QMu QhT QRb Qqx.

Import QbQS QQF Qzj QPh Qxp QAA.


Import QOe QSR QC0 QDz Qpt QjB Qrj Qxx Qm0 QyU QBj QpO Qcg Qpe QcX Qd8 Qqg QcD QbK QQ5 Q29 QwB QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj QI6 QIy Qp8 QKb Qgq Qyi Qul Qpc QKB QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QjV.

Import Qcb Qpc QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qby QaC QJI QBM QFG QKp QFg QBn QhE QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE QaA QbG Qcl Qbs Qbj QaR Qb9 QLV QJG QfV QaI QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP QOQ Qbp Qhz QGi QBl QkD Q5G Qkr Qgl QGX QdL QbU QdQ Qi3 Qjq.


Import Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 QeV QhL QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QqL QdZ Qsc QlW QyN QyS QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD ProtectedGlobal.
Import QaO QWp QIg QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QbQl QbQn Q29 QuU Qnm Qdn QbC QpG Qqc Qah Qce QkB QQa QyA QaJs Qjv.

Import QlQ.

Import Qvg.

Import QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI QxO Qgu QEW QOa QbF.

Import Qpt QcZ Qbu QbX Qrg QDk Qkn QSx QCI QadJ Qji QbI Qay Qdh QaD QbL QeZ Qd1 QnV Qep Qps Qy8 QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe QY6 QlH QqE Qwe QBF Qaf QaMd Qxx QbQo QN5 QWN QbY Qbi Qba QaP QaG QqA QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 QL0 Quj Qda QLS Qj6 Q0m QcO Qcm QiN QAY Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Base.
Import panSem.
Import Ast HostMemory.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qeo Qpm Qe2 Qnk QcA QcH Qn5 QgL QaU Qbq Q6P Qsu QpW Qsz QeF QeI Qgr Qbo QaI Qmc QkE Qas Qcp Qae QWR Qjl Qfb QjA Qkb QdX QbT Qkz Q1p QGL QIQ QVN QMM Q3y QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk Qtj.

Import Qtt.


Import Qar QG QaL QaX Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH Qb3 QkM Qd3 QaJ QZ Qac Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF Qqj Qfv Qse Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau Qai QoI Qdg BBCopy.
Import QjL Qnp Qga Qhl Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import Qbrl Qw1 QkR Q8V QA9 QVd QFZ QY QT QU Qwg QbQJ Qap Qa9e Qbh QaF Qpe QQ Qab QOt Qbrd QJ Qyg Qag Q2t QN Qba Qgn Qay.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QA9 Qbre Qd9 QbY Qjv Q3a QFZ QY QT QU Q7V Qwj QF9 QUw Qap QaK QaG Qak QaF Qpe QQ Qbn QN Qba Qgn QFR Qc0 Qay.
Import SourceSemantics Parameters.
Import QY QpO QT QU QN5 QUs QBF QjB QaD Qaf QJ Qac QN.
Import words alignment.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco Qjw Qgj Qc6 Qdp Qjn Qae QZl Qaa Qdb Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 Qfc Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QeT QVW QaQ QcC Qqr Qlt QaB QhR QcW QgD QaA Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qay Qcp QhE Qacw QeP Qbj Qbz Qap QaF QkB QDO Qd3 Qbn Qc0 QFZ QBF QaK Qpe Q7V QN5 QUw Qah Qce Qeu QfF QdT QbF QRn QaG.

Import Qcd5 Qb8W Qcd6 QOt Qb8V QbQI Ql5 QnA Qbq Q7R Q6z QHJ Q2g Qan Qbp Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.


Import QbI Qak Qae Q8g QRn Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk Qda QaV Qbfw Qbrq Qbrf Qbrg Qt7.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation root:=QG.entry_call.

 



 
End Qcd8.

Module QJR.
Import QaO Qa0 Qdv Qah QayX QaMf QTG QlW QrI Qrw QWx QTp QakF QRK QOe QwB QQ5 QQF Qa2 QC0 Qel QDz QdZ Qpt QjB QpO Qao QbF Qpe QcX QSR QAs Q93 QDO QS2 Qay Qkk Qsk Qwk.

Import Qgl Qa1 QWN QdL Qd4 Qy3 QbDZ Qkr QbbO QvS QbNi Qcg QbrY Qbfr QbiB Qb8 QU2 Qpd QUD QRh QBM QhE Qbrl QbrZ Q83 Qbi9 QyU QBj QvX Qxx Qb9q Q87 Qbro QbbN QUs QFZ Qrj QFR Qa6 Q5o Q6B Q99 QEk Qb9z Qb9w QzA QAw Q9f Qm0 QfN QRG Q2e QPV Qy0 QsJ QiP QUL Q9K Q4n QeN Qy8 QbQf Qba QLD Qbi Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.

Import Qeo Qpm Qe2 Qnk QcA QcH Qn5 QgL QaU Qbq Q6P Qsu QpW Qsz QeF QeI Qgr QaI Qmc QkE Qas Qcp QWR Qjl Qfb QjA Qkb QdX QbT Qkz Q1p QGL QIQ QVN QMM Q3y QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk Qtj.

Import Qtt.


Import Qar.


Import Qbm.

Import Qbe Qnt QbM Qcz QcO QlT Qo3 Qid Qlc QdH Qb3 QkM Qd3 QaJ Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF Qqj Qfv Qse Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QoI Qdg BBCopy.
Import QjL Qnp Qga Qhl Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import Qbrl Qw1 QkR Q8V QVd Qwg QbQJ Qa9e Qbh QOt Qbrd Qyg Q2t QA9 Qbre Qd9 QbY Qjv Q3a QFZ Q7V Qwj QF9 QUw QaK QaG Qpe Qba Qgn QFR Qay QpO QN5 QUs QBF QjB QaD QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco Qjw Qgj Qc6 Qdp Qjn QZl Qaa Qdb Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qaj Qau Qap Q0t Qpx Qr6 Qi1 Qfc Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX QaF Q0e Qb7 Q5p Qjq QnO QaX QdG Qe3 Qdk QbI Qrq QT1 Q41 QSU QaQ QbQ Qav QPJ QrA QZ QTh QTk QE7 Qf8 QEg Q15 Qfu Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QeT QVW QaQ QcC Qqr Qlt QaB QhR QcW QgD QaA Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qay Qcp QhE Qacw QeP Qbj Qbz QkB QDO Qd3 Qbn Qc0 QFZ QBF QaK Qpe Q7V QN5 QUw Qeu QfF QdT QbF QRn QaG.

Import Qcd5 Qb8W Qcd6 QOt Qb8V QbQI Ql5 QnA Qbq Q7R Q6z QHJ Q2g Qan Qbp Qad Qbfw Qbrq Qbrf Qbrg Qt7.

Import Qbrb QY QpO Qah QU QUs Qce Qpt QvX Qap QaF QJB QQ Qrj Qac QN QcK Qfv.
Import SourceAllocation.
Import Qbra Qbrb Qbfs Q83 Qbi9 QUF Q99 QbR Qar QY Qcx QfN QbM Qn5 QQ QJN QbQt QOb Qb9q QUL Qac QcZa QcZb Qoy QeN QdB Qba Qgn Qd8 QcZZ QcZe Qm0 QvX Qrj Qxx Qap Qpt QU Qbz QRa Qpd Qcg QaO QwY QUs QbbN Qbrp Qbrc QcZf Qbft QjB QcQd QbT Qab QbQ8 Q7a Q5J Qb6 QHg Qqp Qb8 QZ QaA QcZ QcZc QcQ3 Qkm Q7b QcQR QcQU Q82 QcQ4 Q3a Qaz Qct Qfv QRv Qkz QaQ QbU Qao QN QT QJ Qaf Qax Q4A QjD Qa2 QaF QQO Q8s QZq Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbJ QaF QJ Qaf QN QT QP1 QoA Qap QZ QbU QQ ProtectedGlobal Qah Qe8 QdW QcR Qbg Qag QeA Qeu QfF QiA QvN Qnf QRb Qdv Qce Qa2 Qao Qaa Qbw QbX QlW QaU QY Qxp.
Import panSem.
Import QiA Qoa QcH Qe2 QOQ Q75 QdP QG QhT QpP Qbh.
Import Qxw QRM QQz QGX QMu QPh QEz Qbw Qbq QaU QaF QbF QU QN QT Qaf Qab QQ Qoy QdB QaC QkU QY QaJ ProtectedGlobal QP1 QoA Qao QaA Qar QbU Qhz Qnf QlW QbI Qbg Qad Qae QaH Qac Qap.
Import QP6 Qb5C Q94 QOX QaO QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz Qak QcX QaN Qag QbDB Qe8 Qax Qah Qdv Qci QhB QcR Q0K QJ Qa2 Q6n Qaa Q8R Qpt QjB QaP Q5R QzP.
Import lemmas.
Import QT QN QU Qbm QdQ Qi3 Qap QaF Qjq Qep QaL QaX QJ Qac.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW.
Import extra.
Import QbAX Q78 Q9e Qnf Qh7 QMu QhT QRb Qqx Qox Qd9.

Import QbQS QQF Qzj QPh Qxp QAA.


Import QOe QSR Qa2 QC0 Qel QDz QdZ Qpt QjB Qrj Qxx Qm0 QyU QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 Qac Qag Qdv Qah Qay QlW Qrw Qqg QcD QbK QQ5 Q29 QwB QrI QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QjV QlH.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ QtB Qbp Qhz QGi QBl QkD Q5G Qkr Qgl Qeo QGX QdL QbU Qbm QdQ Qi3 Qjq.


Import QaG Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QyU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qkw Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL QdZ Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD Qbz QcA Qc0 Qxx ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT QBF Qbi Qde Qcn QrV Qau.



Import Q8g QRn Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk Qda QaV QbQl QbQn Q29 QAY QuU Qnm Qab Qae QaJ QZ Qdn QbC QbB Qcm Qa4 Qaj QpG Qqc Qah Qce QkB Qaa QaL QbP QbY QQa QyA Qba QaJs Qjv QaF Qbn Qai QlQ QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU Qap QxI Qam QxO Qgu Qag QQ QEW QOa QbF.

Import Qpt QcZ Qbu QbX Qrg QDk Qkn QSx QjB QCI QadJ QaU Qji QbI QaX Qbe Qay QY Qdh Qac Qak Qcx QaD QbL QeZ Qd1 QnV Qjo Qc4 QiN Qep QJ QN QG Qps Qy8 Qb4 Qat QaE QT Qaf QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe.
Import ffi.
Import QT QN Qaa QY6 QlH QqE Qwe Qkw QBF Qaf QaMd Qxx QbQo QN5 QWN QQ Qap QbY Qbi Qba QaP Qak QaG QqA QY QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 QL0 Quj Qda QLS QZ Qbz Qj6 Q0m QcO Qcm QiN QAY QwT Q3k QJ QbKl QjD QRn Q5o Q6B Qcd7 Qcd8.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.

 



Lemma Yik6 {F}(s:state 64 F)(P Q:word 64->Prop):
(forall a,Q a ->P a) ->YuL s P ->YuL s Q.
Proof.
intros Sub Sites en dst src R D Src;destruct(Sites en dst src R D Src)as[Z|[Upd|[(c&Fc&Sm&Low)|(ok&on&oo&oc&sz&st&Rd&Hi)]]].
- left;exact Z.
- right;left;intros u key val Ru T K V;destruct(Upd u key val Ru T K V)as[(ks&stride&nodes&rt&live&tag&A1&A2&A3&A4&A5&A6&A7&A8)|Free].
+left;exists ks,stride,nodes,rt,live,tag.
refine(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7 _))))))).
intros leaf Lf Pth;destruct(A8 leaf Lf Pth)as(NZ&Same&Acc).
exact(conj NZ(conj Same(fun a A=>Acc a(Sub a A)))).
+right;intros z rv Run;destruct(Free z rv Run)as(W&Dis&Wr);exists W;split;[intros a A B;exact(Dis a(Sub a A)B)|exact Wr].
- right;right;left;exists c;split;[exact Fc|split;[exact Sm|intros a A;exact(Low a(Sub a A))]].
- right;right;right;exists ok,on,oo,oc,sz,st;split;[exact Rd|intros a A;exact(Hi a(Sub a A))].
Qed.





 
Definition Yik7(p:prog 64):bool:=match p with
|Call _ f _=>Ydr[strlit "incorporate_child_on_success";strlit "create_finish"]f
|DecCall _ _ f _ _=>Ydr[strlit "incorporate_child_on_success";strlit "create_finish"]f
|_=>false end.
Definition return_mark(p:prog 64):bool:=existsb Yik7(subs p).
Definition Yik8:=Eval vm_compute in grow_preparation 24(source_callees(Yh guestFn_finish_child)).
Example finish_lexical_scope:
forallb(YaG return_mark(Ydr Yik8))(functions guestAst)=true/\
forallb(YaG(fun _=>false)(Ydr Yik8))(functions guestAst)=true/\
excludes_site(fun _=>false)(Ydr Yik8)(Yh guestFn_finish_child)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yik9 {F}(en u:state 64 F)q:code en=Yi ->reached Qcx.finish_body en q u ->
return_mark q=true ->lreach(Yh guestFn_finish_child)en q u.
Proof. destruct finish_lexical_scope as(M&C&B);exact(YMG _ _ _ _ _ _ M C B). Qed.
Example YikA:return_mark Ydd=true/\return_mark Yd4=true/\
return_mark Ycr=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma merge_entry {F}(s t:state 64 F):evaluate(Ydd,s)=(None,t) ->
exists args body ls rt,QJ.entry_call s(strlit "incorporate_child_on_success")args body ls rt.
Proof.
intro Run;unfold Ydd in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Clock in Run;[discriminate Run|].
exists[Var Local(strlit "child")],p,ls,sh,vs;split;[exact A|split;[exact L|now apply N.eqb_neq]].
Qed.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yj t parent i=Yj s parent i) ->Good s ->Good t).
Local Lemma good_frame(s t:S):Yl t=Yl s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold Yj;now rewrite(f_equal(@memory _ _)Eq:memory t=memory s). Qed.

Lemma YikB(s t:S)child empty o:
Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yj s child 160=panSem.Word(n2w 0) ->
(forall u,eval(set_var(strlit "empty")(ValWord empty)s)(Cmp NotEqual(YkV 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
evaluate(Yzi,(set_var(strlit "empty")(ValWord empty)s))=(o,u) ->Good u) ->
evaluate(Yi1,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YSM=Some(ValWord(n2w 1)))by(unfold YSM;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[Yi1 Yd4]iota beta zeta in(match Yi1 with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YSM YbNm other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbNm,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbNn,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YkV 160)(panLang.Const(n2w 0)):exp 64).

rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YkV 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YkV 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(Ymk _ _ _ _(QU.Ybd x _ _(n2w 160)Cx)E)as Cell.
change(Yj s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as<-.
assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(Yzi,x)=(r,v))in Choice.
assert(Ex:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
eapply good_frame with(s:=v);[reflexivity|exact(Arm v T Choice)].
Qed.

Theorem YikC(s t:S)child empty r:
mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yj s child 160=panSem.Word(n2w 0) ->
YH parent ->YF s parent ->
(forall u o,eval(set_var(strlit "empty")(ValWord empty)s)(Cmp NotEqual(YkV 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
evaluate(Yzi,(set_var(strlit "empty")(ValWord empty)s))=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(Yd4,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(Yi1,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(YikB s u child empty o K Ch Empty Flag
(fun z T R=>Arms z o T R F)B F). }
change(evaluate(Seq Yi1 Yi0,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yi1,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yio Yi1 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YQ _ _ _ _ Prefix M)as Mu.

assert(Ev:YF u parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(Yi1,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yh8S parent prev Gap Good KeepGood u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.

Lemma YikD {F} p0(start u:state 64 F)empty:
reached p0 start Yd4 u ->Ya u(strlit "kind")(n2w 2) ->
FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty) ->
eval(set_var(strlit "empty")(ValWord empty)u)(Cmp NotEqual(YkV 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
reached p0 start Ydd(set_var(strlit "empty")(ValWord empty)u).
Proof.
intros At K E T.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval u YSM=Some(ValWord(n2w 1)))by(unfold YSM;cbn[eval];rewrite K;reflexivity).
pose proof(reached_child _ _ _ _ _ _ A0(branch_run YSM _ _ u _ G))as A1.
change(reached p0 start YbNm u)in A1;rewrite(proj1 create_choice_shape)in A1.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run _ _(Var Global(strlit "evm_empty"))_ u(ValWord empty)E eq_refl))as A2.
rewrite(proj2 create_choice_shape)in A2.
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ T))as A3.
change(reached p0 start Yzi(set_var(strlit "empty")(ValWord empty)u))in A3.
rewrite create_success_structure in A3;exact(reached_child _ _ _ _ _ _ A3(seq_left_run _ _ _)).
Qed.

 
Lemma YikE(s t:St)child parent prev hp P r:
mapped s ->Ya s(strlit "child")child ->YH parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Ya3 s parent prev ->Yk8 s parent prev ->Yo s hp ->w2n hp<=scratchStart ->
YiX s parent P ->YuL s(Yh8o parent) ->
(forall a,evaluate(Ydd,s)=(None,a) ->parent_fields s a parent) ->
evaluate(Yzi,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
spendable t parent<=spendable s parent+spendable s child.
Proof.
intros M Ch Fr Gap Low Room Stack Bank Hp Hi Log Union Fields Run Flow;rewrite create_success_structure in Run.
destruct(Ypr Ydd YIm _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)Run Flow)as(c&Merge&Tail).
pose proof(Fields c Merge)as Keep;pose proof(YQ _ _ _ _ Merge M)as Mc.
pose proof(pre_keys Ydd s c None(proj1 M)ltac:(cbn;tauto)Merge)as K.
pose proof(Yijp s c parent child hp P M Fr Gap(proj1 Stack)Ch Hp Hi Log Union Merge)as Pay.
destruct Stack as(Act&Cur& (ew&Emp) & (base&sp&cap&fp&top&Rest)).
assert(Stc:Ya3 c parent prev).
{ split;[exact(YHP s c parent K Act)|split;[rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur|split;[exists ew;exact(YfTo s c ew K Emp)|]]].
exists base,sp,cap,fp,top;rewrite !Keep by(unfold Yz3;cbn;tauto).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto));exact Rest. }
assert(Bc:Yk8 c parent prev).
{ refine(Yzf s c parent prev _ Bank);intros i I;apply Keep;unfold Yz3;cbn in I|-*;tauto. }
pose proof(creation_result_slots c t parent prev r Mc Fr Stc Low Room Bc Tail Flow)as Slots.
rewrite(Yik1 c t parent)by(intros i I;apply Slots;cbn in I|-*;tauto);exact Pay.
Qed.

Lemma scratch_order_up a b gs:a<=b ->Yd7 a gs ->Yd7 b gs.
Proof. intros Le(fp&sp&F&T&A&B);exists fp,sp;split;[exact F|split;[exact T|lia]]. Qed.
End QJR.

Module QBQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid QbRQ Qjj BBCopy Qef Qdg QxQ Qb8 QT Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak Qbr Qf5 QbM Qaj QaM QO5 QcO QbB Qa4 QQ QaL Qjo Qab QcMI QcOx Qkz Qai QaE QJ Qgr Qac Qaa QaI QN QjM QAu QG Qat QpI Qil QnI QtU Qee QlF QaW Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Import ListNotations.

Definition YikF(start:state 64 HostMemory.HostMemory)lower:=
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
Ybg a ev msg/\YcB bs tx msg fence first x ev/\
(Yad a ev ->Y8(dec_clock x) ->
forall h pre,reached YA a(Yh(Yaz(w2n op)))h ->
Yl h=Yl(Ya0 a(n2w(w2n op))) ->
evaluate(before_mark YbX(Yh(Yaz(w2n op))),h)=(None,pre) ->
lower<=clock pre ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\
YbY pre tx/\
forall spec,List.In spec tx_rows ->YfW pre tx spec).

Lemma YikG input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YS0[60;59]start lower ->
YikF start lower ->YBk start lower.
Proof.
intros D start U P AWH Lookup GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap.
pose proof(YiBA _ _(YiBC[60;59]_ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
Lop ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
destruct(Yi7z a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Yh7(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycl a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj RM(conj Links(conj Targ _))).
intros Pb Arena h pre AtH En Prefix Time.
destruct(Carry Pb Arena h pre AtH En Prefix Time)as(Log&Order&Linked).
destruct(YiEK input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site AtH Body Low Lop(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))En Fr Gap Ex Arena Lay Links W1 W2
Pb RM(YfT bs tx msg fence first x a ev eq_refl Targ)Log Prefix)
as(Pass& (R&_&Reads) &J).
exact(conj(YHi x a pre ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl)Pass)
(conj(conj R(conj Reads(conj Order Linked)))J)).
Qed.
End QBQ.

Module Q1r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QeC QuT QAi Q0n Qai Qer Qew QdK Qaa QN QZr QwO QBQ QjM QG Qil QlU.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst Yi evaluate.
End Q1r.

Module Qcd9.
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
Import Qdw QTM Qb5 Qgx Qb0 QY QT Qah QU QbC Qdq Qau Qah5 Qaj QaM Qev Qb60 Qb1f QQ Qab Qai QJ Qac QqU Qaa QN QG QcHF Qam Qlr Qae.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Definition YikH {F}(start:state 64 F)lower bo off i:=
Yexz start lower bo off i/\
forall b z h t,reached QG.entry_call start YkH b ->
FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->
evaluate(Yj2,b)=(None,z) ->reached YkH b Yjl h ->
Yl h=Yl z ->clock h<=clock z ->evaluate(Ygr,h)=(None,t) ->
lower<=clock t ->Yj t bo off=Yj b bo off.
End Qcd9.

Module QcdA.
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
Import Qe7 QeC BBCall QbRM QfA BBCopy QtI QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QeA QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QwL Qis Qcy QwO Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNk QlU QCV QtU Qav.
Import Qab QQ Qaj QN QJ QcNl QcKy QbNn Qqk Qac Qb3 Qap Qjk QjT QcNm QcJv QcPc.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Import QcNo QbM Qs2 QbY QbP Qkb Qau Qqk Qe7 Qid QbRQ QeC QfA QkN Qb5 QvQ QjC Qvr QaF QaM QcO QcDy Q0n QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QZr QwO QcFy Qxl QG Qru Qwo Qnh Qu7 QuP Qil QcNl Qjk QcNn QlU QCV QtU QbRR Quk QcNp Qvc QpI.
End QcdA.

Module QcdB.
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
Import Qe7 QeC BBCall QbRM QfA BBCopy QtI QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QeA QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QwL Qis Qcy QwO Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNk QlU QCV QtU Qav.
Import Qab QQ Qaj QN QJ QcNl QcKy QbNn Qqk Qac Qb3 Qap Qjk QjT QcNm QcJv QcPc QcO2 QcdA.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Import QcNo QbM Qs2 QbY QbP Qkb Qau Qqk Qe7 Qid QbRQ QeC QfA QkN Qb5 QvQ QjC Qvr QaF QaM QcO QcDy Q0n QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QZr QwO QcFy Qxl QG Qru Qwo Qnh Qu7 QuP Qil QcNl Qjk QcNn QlU QCV QtU QbRR Quk QcNp Qvc QpI.
End QcdB.

Module QcdC.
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
Import Qe7 QeC BBCall QbRM QfA BBCopy QtI QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QeA QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QwL Qis Qcy QwO Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNk QlU QCV QtU Qav.
Import Qab QQ Qaj QN QJ QcNl QcKy QbNn Qqk Qac Qb3 Qap Qjk QjT QcNm QcJv QcPc QcO2 QcdA QjM QcdB.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Import QcNo QbM Qs2 QbY QbP Qkb Qau Qqk Qe7 Qid QbRQ QeC QfA QkN Qb5 QvQ QjC Qvr QaF QaM QcO QcDy Q0n QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QZr QwO QcFy Qxl QG Qru Qwo Qnh Qu7 QuP Qil QcNl Qjk QcNn QlU QCV QtU QbRR Quk QcNp Qvc QpI.
End QcdC.

Module QcdD.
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
Import Qe7 QeC BBCall QbRM QfA BBCopy QtI QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QeA QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QwL Qis Qcy QwO Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNk QlU QCV QtU Qav.
Import Qab QQ Qaj QN QJ QcNl QcKy QbNn Qqk Qac Qb3 Qap Qjk QjT QcNm QcJv QcPc QcO2 QcdA QjM QcdB Qk0 QcOP QcdC.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Import QcNo QbM Qs2 QbY QbP Qkb Qau Qqk Qe7 Qid QbRQ QeC QfA QkN Qb5 QvQ QjC Qvr QaF QaM QcO QcDy Q0n QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QZr QwO QcFy Qxl QG Qru Qwo Qnh Qu7 QuP Qil QcNl Qjk QcNn QlU QCV QtU QbRR Quk QcNp Qvc QpI.
End QcdD.

Module QcdE.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPa QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdD QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdE.

Module QcdF.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdE QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdF.

Module QcdG.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdF Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdG.

Module QcdH.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdG QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdH.

Module QcdI.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdH QcHN QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdI.

Module QcdJ.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdI QcHO QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdJ.

Module QcdK.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdJ QcHT QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdK.

Module QcdL.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdK QcHU QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdL.

Module QcdM.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdL QcHZ QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdM.

Module QcdN.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdM QcHb QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdN.

Module QcdO.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdN QcHz QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdO.

Module QcdP.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdO QcI2 QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdP.

Module QcdQ.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdP QcI3 QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdQ.

Module QcdR.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdQ QcI4 QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdR.

Module QcdS.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdR QcI5 QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdS.

Module QcdT.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdS QcI7 QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdT.

Module QcdU.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdT QcI8 QcHK QcI7 QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdU.

Module QcdV.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdU QAi QcI8 QcHK QcI7 QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcdV.

Module QcdW.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdV QAi QcI8 QcHK QcI7 QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.


Import QcH9 QcSV Qka Qam Qct Qg6 QEH QaN Qn1.
Definition YikI(start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
Y4u start pre m env first lower bs pl rows n bo arr ws cells ->
YcG pre bs/\(forall p,caller_path(Yfe "price")YfP p(Yde false)m ->
caller_path YeB Yd9 env YfP p ->lower<=clock p ->
Yaw p ->Yaw env).

Lemma YikJ input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YikI start lower ->YhtN start lower.
Proof.
intros D start U P Step pre m env first bs pl rows n bo arr ws cells Path.
destruct(Step pre m env first bs pl rows n bo arr ws cells Path)as(Link&Pass).
split;[exact Link|intro Fresh].
destruct(YiMm input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells D U P Path Fresh)
as(p&Head&Tail&Time&Live).
exact(Pass p Head Tail Time Live).
Qed.
End QcdW.

Module QcdX.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdW QAi QcI8 QcHK QcI7 QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.


Import QcH9 QcSV Qka Qam Qct Qg6 QEH QaN Qn1.

Import QJ QcSW.
Definition YikK(start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
Y4u start pre m env first lower bs pl rows n bo arr ws cells ->
YcG pre bs/\(forall p,caller_path(Yfe "price")YfP p(Yde false)m ->
caller_path YeB Yd9 env YfP p ->lower<=clock p ->
forall bound,child_run YfP p YsG bound ->
caller_path YeB Yd9 env YsG bound ->
Yaw bound ->Yaw env).

Lemma YikL input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YikK start lower ->YikI start lower.
Proof.
intros D start U P Step pre m env first bs pl rows n bo arr ws cells Path.
destruct(Step pre m env first bs pl rows n bo arr ws cells Path)as(Link&Pass).
split;[exact Link|intros p Head Tail Time Live].
destruct(YiMn input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells p D U P Path Head Tail Live)
as(bound&Edge&Post&Links).
exact(Pass p Head Tail Time bound Edge Post Links).
Qed.
End QcdX.

Module QcdY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QJQ QcEB QbWn Qd0 QhQ QnS Qca QbX7 Qb2P QcEb QcEc Qb2R QcEm Qb2U QcE8 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import Qcc QLG Qez Qc1 Qb1 Qar Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaV QbL Qad QaB Qn1 QcEL QJQ QcEV QcEU.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Import QcH9 QcS1 Qct.


Import QbWh QcB QSM QcS3 QcS4 QcS5 QcE7.
Definition YikM(start:state 64 HostMemory.HostMemory)lower:=
forall out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage,
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
reached QG.entry_call start Yas out ->reached Yas out YfP price ->
reached YfP price(YqC balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached Yas out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycx bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->YhC tx storage s ->
evaluate(YqC balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->

Yaw s ->Yaw t.

Theorem YikN input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y4u start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(Yfe "price")YfP p(Yde false)m ->
caller_path YeB Yd9 e YfP p ->

child_run YfP p YsG bound ->
Yaw bound ->

YikM start lower ->Yaw e.
Proof.
intros D start U P(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap)Head Tail Edge0 Links Edits.
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y2V start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUO start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im&FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(Yn _ _ _ _ _ _ At A)as Rp.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct ProofBatch0117.QcDz.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc5 YhT _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yen6 input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
destruct(Yhm3 input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound0&Edge&TailB&Sb&Mb&Lb&Cb&CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.

assert(E:bound0=bound)by exact(YiM1 p bound0 bound(YP _ _(proj1 M)_ _ Rp)Edge Edge0).
subst bound0.
destruct(YiM2 input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Links)
as(q&Qsite&Final&Sq&Lq&Cq&Mq&LookupStorage).
pose proof(reached_child _ _ _ _ _ _(reached_root YfP p)Edge)as StepB.
pose proof Empty as(_&Htx&_).
pose proof(Yn _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(Yn _ _ _ _ _ _ Step A)as FromPre.
pose proof(YP _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")Ynq Yal=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")Ydj Yal=true)FromPre));exact Journal. }
destruct(YWr start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&actual&_&_&Names).
destruct(Names _ _(reached_root YfP p))as(J0&_);rewrite Jp in J0;injection J0 as<-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.

set(regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key).
refine(proj2(YiM3 input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia)
(Low c InC)Buf ltac:(lia)Fit Q Sq Order ltac:(intros b0 len[[_ Hi]|[-> ->]];lia)_(conj Lq(conj Cq Eq))Mq)).
intros balance u v r R Jv ArgName(LayEd&ScanEd&EmEd)BodyEd TimeEd EndJ WordsEd.
exact(Edits out p u v balance r bs pl rows n bo arr tx log buf c dir floor key storage
Ro Site R BoP Jv ltac:(intros en nib R0 Nib NB b0 len[[_ Hi]|[-> ->]];lia)
ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q ArgName LayEd ScanEd Order EmEd BodyEd TimeEd).
Qed.
End QcdY.

Module QcdZ.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdX QAi QcI8 QcHK QcI7 QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.


Import QcH9 QcSV Qka Qam Qct Qg6 QEH QaN Qn1.

Import QJ QcS3 Qb2d.

Import QcdY.
Definition YikO(start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
Y4u start pre m env first lower bs pl rows n bo arr ws cells ->
YcG pre bs.
Definition YikP start lower:=YikO start lower/\YikM start lower.

Lemma YikQ input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YikP start lower ->YikK start lower.
Proof.
intros D start U P(Index&Edit)pre m env first bs pl rows n bo arr ws cells Path.
split;[exact(Index pre m env first bs pl rows n bo arr ws cells Path)|].
intros p Head Tail Time bound Edge Post Live.
exact(YikN input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells p bound D U P Path Head Tail Edge Live Edit).
Qed.
End QcdZ.

Module Qcda.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L QEH Qc5 Q9d QbWh QagM Qaag QbWi Quw Qbp QSM Qb2c QcE0.

Import QcQE Qgd QcQD Qct.
Theorem YikR input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out(YqC balance)s ->
(forall en nib,reached Yas out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycx bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(YqC balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yaw s ->exists mid fin,reached(YqC balance)s YwG mid/\
evaluate(YwG,mid)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\clock t=clock fin/\
Ycx bs pl rows n bo arr tx log buf regions mid/\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\
Yaw mid/\
Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YhC tx storage s ->YhC tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut Links.
pose proof(Yn _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(YqC balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Self Run)
as(vs&pc&ls&rt&value&z&fin&Args&Look&Enter&Get&Next&Rest&Exit&Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YEf input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(YiIJ input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce(Yce s en eq_refl Links)Q Name Get ltac:(lia))
as(Lz&Cz&Kz).
assert(Amount:YgPc b balance).
{ intros Bal x X;apply(YgPf start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(YhlY _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yab h(n2w 56))in*.
assert(Ht:Yo mid top)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbh.reached_byte_order _ _ _ _ At);symmetry;exact(Qbh.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)
ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(YZA b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+refine(Y5F b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm h top Hp Ht
ltac:(lia)Dm Be _(Yce z b eq_refl Kz)).
intros hh x Hh _ Ex;change(Yo z hh)in Hh;unfold Yo in Hh;rewrite Hp in Hh;injection Hh as<-;exact(Old x Ex).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(Yemq bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End Qcda.

Module Qcdb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qar QDi Qgm Qcr QaC QgO Qb1 Qdc Qbt QcF Qbd QaW Qae Qad QZ Qbs Qcl Qaq QY QaH.
Open Scope N_scope.
Import QGN Qcj Qas QbA Qbb Qa5 QbR QbQ Qez Qb2y Qh5 Qe9 Qd7 QS1 Qdf Qhv QauA QQ.
Import Parameters.

Import QEU QGJ.
Import Ast.
Import QcE2 QiX QEY QT Qez Qac QN QJ QU Qcw Qaz QaQ Qab QcE3 QcE4 QAa Qbo QaB Qeb QaW Qaf Qay.
Import extra.
Import QcE5 Q6x QbP8 QVj QcN Qaak Qag Qaag QRg Qaw QaB QcK QgB.

Import QcSH QcQF Qgd Qct.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout:= (Ycx bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition YikS(s:state 64 F):=
layout s/\scan s/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
Yj s tx 32=Word storage/\ Yd6 s storage.
Theorem YikT(s t:state 64 F)val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
query_owned extra key ->YikS s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->
Yaw s ->YikS t/\Yaw t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
set(kept:=Yaw(F:=F)).
set(P:=fun u:state 64 F=>exists v,mapped v/\Yy u=Yy v/\memaddrs u=memaddrs v/\be u=be v/\YikS v/\kept v).
assert(Get:forall u,P u ->YikS u/\kept u).
{ intros u(v&Mv&Data&Dom&Byte& (Lv&Cv&J&Cap&Sl&Rt) &W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu&Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
split;[unfold YikS,Yd6,Yj in*;rewrite Mem,Gl;auto 9|].
exact(YG3 v u Data Dom Byte W). }
assert(Build:forall u,mapped u ->YikS u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:Yd4e P).
{ intros u v Mem Gl Dom Be(x&Mx&D&B&E&Invx&W);exists x;unfold Yy in*;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(Yg3a P key Data _ _ s t val ret M(Build s M Inv Links)Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl)as(Sv&Root).
apply Build;[exact(YQ _ _ _ _ Write Mu)|unfold YikS,Yd6;rewrite Root;auto 8|].
exact(YiMN u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write W).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
pose proof Lu as((h&os&fs&Hp&Al&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybl _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (Access&Field) &_).
assert(Empty:Y2N u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YO9 u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_);apply(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.
Lemma YikU(u v:state 64 F):
Yl v=Yl u ->YikS u ->YikS v.
Proof.
intros Frame(Lu&Cu&J&Cap&Sl&Rt);split.
- change(layout(Yl v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(Yl v))(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals(Yl v))(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
Yj(Yl v)tx 32=Word storage/\Yd6(Yl v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem YikV(s t:state 64 F)val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
query_owned extra key ->YikS s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->
evaluate(YwG,s)=(Some(panSem.Return ret),t) ->
Yaw s ->YikS t/\Yaw t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
destruct(YaD _ _ s t ret(eq_refl:falls_through(Yzk(strlit "modify_state_commit")
[panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u&Call&End).
destruct(Yd4k s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val
(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en&fin&rv&Body&A&V&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(YikT en fin val rv Me Low Past Tx Floor Cell Buf Code Q
(YikU s en Entry Inv)A V Body(Yce s en Entry Links))as(I&W).
pose proof(eq_trans(YjD _ _ _ _ End)Exit)as Last.
split;[exact(YikU fin t Last I)|].
exact(Yce fin t Last W).
Qed.
End SenderCommit.
End Qcdb.

Module Qcdc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L QEH Qc5 Q9d QbWh QagM Qaag QbWi Quw Qbp QSM Qb2c QcE0 QcE1 QcE6 QbX7 QaC Qrr QcN.

Import QcdY Qcda Qcdb Qgd Qct.
Theorem YikW input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YikM start lower.
Proof.
intros D start U P out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions
Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut Links.
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(Yn _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YikR input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut Links)
as(mid&fin&Visit&Commit&Exit&Time&Lm&Cm&Words&A& (copied&V) &Root).
destruct(YWr start price lower bo M(Yae _ _ _ D)U P Rp
ltac:(pose proof(YaE _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)
as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(Yva input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(Yn _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp(Yn _ _ _ _ _ _ Site Visit)))as Mm.
destruct(YikV bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm
ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))A V Commit Words)
as(Ifin&W).

exact(Yce fin t Exit W).
Qed.
End Qcdc.

Module Qcdd.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdZ QAi QcI8 QcHK QcI7 QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.


Import QcH9 QcSV Qka Qam Qct Qg6 QEH QaN Qn1.

Import QJ QcS3 Qb2d.

Import QcdY.

Import Qcdc.
End Qcdd.

Module Qcde.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdZ QAi QcI8 QcHK QcI7 QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.


Import QcH9 QcSV Qka Qam Qct Qg6 QEH QaN Qn1.

Import QJ QcS3 Qb2d.

Import QcdY.

Import Qcdc.

Import QaM Qcdd QiK Qcc.
End Qcde.

Module Qcdf.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QvQ QcPb QjC Qvr QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO QjM Qxl QG Qru Qwo Qnh QuP Qil Qjk QcdZ QAi QcI8 QcHK QcI7 QZr Q0n QuT Qaa Qt4 QlU QCV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.


Import QcH9 QcSV Qka Qam Qct Qg6 QEH QaN Qn1.

Import QJ QcS3 Qb2d.

Import QcdY.

Import Qcdc.

Import QaM Qcdd QiK Qcc Qcde.
End Qcdf.

Module Q7j.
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
Import Qe7 Qk0 QeC QfA QkN Qb5 QuT QvQ QU QjC Qcc Qdq Qt4 Qvr Qan Qev Qb5f QAi QPB QcFo QeA QjT Qcn QjS QpR Qai QfS QjJ Qer Qew QdK QJ QqU QwL Qis Qcy QN QwO QjM QhQ Qxl QG Qru Qwo Qnh QuP Qil Qjk Qcdf QcHJ QlU QCV QSE Qam Qd0.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End Q7j.

Module Qcdg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import Qb5h Qb5 QU Qan QcH Qb5e Qb5f QaY Qbx QQ Qdi QQE Qbv Qaf QJ QCy Qa7 QN QhQ Qa2 Qri Qam QiK Qlr Qd0 QHa QG QY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Definition YikX:=spine_route Yewn YaV.
Local Example pointer_after_beacon:unique_route YikX Yewn YaV Yewk/\
preserved_slot_route(strlit "pl")YikX YaV=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YikY {F}(start b:state 64 F)pl table count payload:
mapped start ->reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
Yewp start table count payload ->payload=pl.
Proof.
intros M R Pl(t&bs&At&Cell&_).
destruct pointer_after_beacon as[Origin Slot].
destruct(YeF _ _ _ _ _ _ Origin(proj1 M)At)as(other&Hit&Path).
pose proof(YfG start other b(proj1 M)Hit R)as ->.
unfold Ya in Cell,Pl.
rewrite(YMB _ _ _ _ _ _ _ Origin Slot(YP _ _(proj1 M)_ _ R)Path),Pl in Cell.
now injection Cell.
Qed.
End Qcdg.

Module QyG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qiz QmY QeE QcJJ Qau Qaj QaO QaC QQ Qtf QcJR Qab Qai QJ QbWk Qeu Qaa QN Qa2 QG Qad QcJL QcJH Qam Qae Qay7 Qn1 Qbk Qbl QbH QcG QcU Qeq QagV QIU Qah Qax Qdv Qaf Qao.
Open Scope N_scope.
Local Abbreviation fresh:=Qay7.fresh_tx_call.
Local Abbreviation rest:= (Yde false).
Definition YikZ:=outside_names(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";
"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";
"verify_stateless_new_payload"]).

Definition Yika:=Eval vm_compute in call_closure 5000[](Qdv.callees fresh).
Definition fresh_member f:=existsb(fun k=>bool_decide(k=f))Yika.
Example edit_room_checks:
forallb(Qah.entry_ok(strlit "ts")YikZ)(functions guestAst)=true/\
keeps_key(strlit "ts")YikZ rest=true/\
YCI rest=true/\
forallb(YaG YdWI fresh_member)(functions guestAst)=true/\
excludes_site YdWI fresh_member fresh=true/\
YdWI Yal=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
End QyG.

Module QwQ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaA Qiz QGR Qar QaT QaO QeA QQ QbT QdN Qdn Qbv Qab Qaf Qao QJ QgE Qh4 Qa7 Qaa QN Qa2 QG Qri Qam.
Open Scope N_scope.




Local Example wrapper_lookup:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybf,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi guestAst Ybf Yte.







Import Qag QiD QaR QaI QGU QeE Qah Qa9.
Lemma Yikb {F}(s t:state 64 F)p r log:
code s=Yi ->keeps_key(strlit "journal")Ydj p=true ->
evaluate(p,s)=(r,t) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals t)(strlit "journal")=Some(ValWord log).
Proof.
intros C Check Run J.
rewrite(Yap _ _(proj2(proj1 journal_globals_fixed)) (p,s)C Check _ _ Run);exact J.
Qed.

Definition Yikc {F}(s:state 64 F)bo:=
exists bs pl rows n arr tx log buf msg fence first,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.

Lemma Yikd {F}(s t:state 64 F)bo:
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
Yikc s bo ->Yikc t bo.
Proof.
intros G D E(bs&pl&rows&n&arr&tx&log&buf&msg&fence&first&J&Tables).
exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first.
split;[rewrite(f_equal snd G:globals t=globals s);exact J|].
exact(YzE s t _ _ _ _ _ _ _ _ _ _ _ _ G D E Tables).
Qed.
End QwQ.

Module Q3b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ Qbg QT QU QbE6 QaVx QaT Qdn Qaw Qel Qao QJ Qag QwQ QcD Qa7 QN Qa2 QcJG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import List.
Import ListNotations.
Definition Yike(args:list(exp 64)):=panLang.Call(Some(None,None))(strlit "create_ether")args:prog 64.
Definition Yikf:=Qdn.invokes_name(strlit "create_ether").
Definition Yikg(p:prog 64):=match p with
|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "create_ether")
|_=>false end.


Import extra.
Lemma Yikh {F}(s t:state 64 F)x ret:code s=Yi ->Ya s(strlit "x")x ->
evaluate(Yh guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s.
Proof.
intros C X E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&Args&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udiv,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Ycmi en z v x(n2w 5)C eq_refl eq_refl ltac:(discriminate)Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(Yf5 no_reads Yg5 YhxG eq_refl en last _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Tail)as R end.
exact(eq_trans R D).
Qed.

Definition Yiki f:=bool_decide(f=strlit "udiv_small5") ||arithmetic_reader 5 f.
Lemma Yikj {F}(s t:state 64 F)f args body ls rt rv:
Yiki f=true ->code s=Yi ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->Yy t=Yy s.
Proof.
intros Check C Enter Run;apply Bool.orb_true_iff in Check as[Div|Read].
- apply bool_decide_spec in Div;subst f;destruct Enter as(vs&_&L&_);rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "udiv_small5")=Some([(strlit "x",One)],(Yh guestFn_udiv_small5,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn L)as(x&_&Val& ->).
exact(Yikh(set_locals ls(dec_clock s))t x rv C Val Run).
- destruct(YBi _ _ _ _ _ _ _ _ Read C Enter Run)as(Mem&G).
unfold Yy;now rewrite Mem,G.
Qed.
Fixpoint credit_path(p:prog 64):bool:=match p with
|Dec _ _ _ q=>credit_path q
|DecCall _ _ f _ q=>negb(bool_decide(f=strlit "create_ether")) &&Yiki f&&credit_path q
|Seq a(Seq b rest)=>Yikg a&&Yikg b&&
match collect_sites Yikf rest with nil=>true|_=>false end
|_=>false end.
End Q3b.

Module Q2T.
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
Import alignment.
Import QagN QaB QY QT Qaag QagO QZ QQ Qab Qaf QJ Qac Qag QwQ Qfd Qbo Qbj QN Qad Qbp Qam Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).

Definition Y5s {F} bo(word:word_lab 64)(s:state 64 F):=
Yikc s bo/\Yj s bo 32=word.

Lemma Yikk {F} bo word(s t:state 64 F):
Yl t=Yl s ->Y5s bo word s ->Y5s bo word t.
Proof.
intros E(Group&Slot);split.
- exact(Yikd s t bo(f_equal(@Yy F)E)
(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)Group).
- unfold Yj in*;rewrite(f_equal(@memory 64 F)E:memory t=memory s);exact Slot.
Qed.

Lemma Yikl {F}(s:state 64 F)bo hp:
Yikc s bo ->Yo s hp ->w2n bo+72<=w2n hp.
Proof.
intros(bs&pl&rows&n&arr&tx&log&buf&msg&fence&first&_&
h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Hp.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
exact(proj2(proj2(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto)))).
Qed.






Import QU QbJ.
End Q2T.

Module Qcdh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QcJB QcJC Q5E QcJF QcJD.
Definition Yikm(offset:N)(p:prog 64):=match p with
|Store(Op asm.Add[Var Global _;Const off])_=>negb(w2n off=?offset)
|_=>false end.
Definition Yikn offset p:=YdXl p|| ((YfEM p&&Yikm offset p) ||
(region_store true p|| (region_store false p||YhxA p))).


Lemma Yiko {F}(en:state 64 F)bo offset(value:word_lab 64)p:
offset+8<=88 ->
code en=Yi ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
w2n bo+88<dimword 64 ->Yikm offset p=true ->
YfEM p=true ->YFp Yal en(fun st=>holds(YiB(bo+n2w offset)%w value)(memory st))p.
Proof.
intros Small C Bo BoundBo Different Mark;destruct(YfEO p Mark)as(off&op&xs& -> &Bound).
intros s t r At E Good Held.
pose proof(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ C
(eq_refl:keeps_key(strlit "bo")Ynq Yal=true)At))as K.
assert(A:eval s(Op asm.Add[Var Global(strlit "bo");Const off])=Some(ValWord(bo+off)%w)).
{ rewrite<-(n2w_w2n off);apply Ydx;rewrite K;exact Bo. }
apply(holds_local(YiB(bo+n2w offset)%w value)(memory s)(memory t));[|exact Held];intros a ->.
destruct(eval s(Op op xs))as[v|]eqn:V.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _<-;reflexivity. }
destruct(Yw9 s _ _ _ V)as[w ->];destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- destruct(YbH _ _ _ _ _ _ A V E)as(_&_&Keep);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;rewrite<-(n2w_w2n off)in Eq;rewrite !Yq in Eq by lia.
unfold Yikm in Different;apply negb_true_iff in Different;apply N.eqb_neq in Different;lia.
Qed.
End Qcdh.

Module Qcdi.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.

Local Example receipt_invoke_path:
prefix_target Ym0[]Yte=Some YcS.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi guestAst Ybf Yte.
End Qcdi.

Module Qcdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QOJ QmY QY QUW QZ QaO QeA QQ Qcdh Qaf QJ Qcdi QwQ QQ9 Qa7 Qaa QN Qa2 Qad Qam QUu Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.



Definition settlement_writer f:=bool_decide(f=strlit "create_ether").
End Qcdj.

Module Qcdk.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar QY QT QU QagO QZ QaC QgO QQ Qab QJ Q2T QwQ QiX Qazx QEE QaI QN Qad QeE Qah Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.







Section Journal.
Context {F:Type}(root:panLang.prog 64)(start:state 64 F)(bo:word 64)(saved:word_lab 64).
Local Abbreviation P:=(Y5s bo saved).
Hypothesis Map:mapped start.






End Journal.
End Qcdk.

Module Q3u.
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
Import alignment.
Import QEh QgZ QeE Qah Qau QaT Qaj Qbk QQ Qtf QEj Qai Qaf QJ Qcdk Q2T Qaa QN QG QcJH Qam Qc8 Qa9 Qca QdI Qa8 Qaz Qby Qar QaI QaC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import SourceSemantics Parameters.
Definition Yikp {F}(s:state 64 F)bo:=
exists bs pl rows n arr tx log buf msg fence first,
Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\ w2n log+YJ<=w2n bo/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
Yaj bs tx/\FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) /\
w2n(YE bs)+64<=w2n bo.

Theorem Yikq input ctxt s0 k en bo lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yal en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
forall p u word,reached Yal en p u ->Y5s bo word u ->
Yikp u bo.
Proof.
intros D start U P Root Time Bo p u word Visit(Group&Slot).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(Yae _ _ _ D)as B.
destruct(YR0 _ _ start en lower ProofBatch0120.QcJH.transaction_output_observer M B U P
Root Time)as(other&init&Name&Init&Ptr&To);rewrite Bo in Name;injection Name as<-.
destruct(Ycz4 start init bo M B Init Ptr)as(key&j&KeyLo&Below&Stable).
destruct(Stable _ _(Yn _ _ _ _ _ _ To Visit))as(J&Capacity&_).
destruct Group as(bs&pl&rows&n&arr&tx&log&buf&msg&fence&first&Journal&Tables).
pose proof Tables as(hp&old&fresh&warm&H&A&Cap&Pos&X&Y&Z&Top&Bs&Ts&_).
rewrite Journal in J;injection J as<-.
destruct output_workspace_checks as(_&_&_&Closed&Good&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good Bad Init)as(q&st&K&Reach&Sub).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ To Visit))as Full.
destruct(YCd input ctxt s0 k st p u bs tx D Reach Full Bs Ts Pos)as(otherlog&Lo&Hi&Entry).
pose proof(YP _ _(proj1 M)_ _ Reach)as Cs.
pose proof(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Cs
(proj1(proj1 journal_globals_fixed))Full))as StableJ.
rewrite Journal,Entry in StableJ;injection StableJ as<-.
pose proof(YlF bs ltac:(lia))as StartKey.
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(base&BG&Sk).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
destruct initialized_tail_checked as(_&_&_&_&StableKey&Keeps&_).
exists base,pl,rows,n,arr,tx,log,buf,msg,fence,first.
refine(conj Tables(conj _(conj Hi(conj Below(conj Journal(conj Capacity(conj(conj StartKey _) (conj _ _))))))));try lia.
rewrite(proj2(Yak _ _ Keeps _ _ _ _ Cs StableKey Full));exact Sk.
Qed.
End Q3u.

Module Qcdl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA Qbg QY QT QSg Qb06 QU Qax QdI QZ QQ Qdv Qbc Qe8 Qab QdW Qac Qag Qaf Qao QacM QJ Qbw QaI QTr QN Qaq Qas Qaz Qby QaQ Qad Qam QaW Qae.

Import QcJQ QcJO QcJP Qah Qoh QB1 QaO.
Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation sk_make:= (Yh guestFn_sk_make).

Example clear_record_checks:
forallb(entry_ok(strlit "ts")YhxV)(functions guestAst)=true/\
keeps_key(strlit "ts")YhxV clear_storage=true/\
forallb(entry_ok(strlit "sk_buf")YhxV)(functions guestAst)=true/\
keeps_key(strlit "sk_buf")YhxV clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qdv.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(YaG Y9f in_clear)(functions guestAst)=true/\
reached_prefix_check Y9f in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
End Qcdl.

Module Qcdm.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaA QY QT QSg Qb06 QU QaC QQ Qab Qac QJ Qkk Qoh Qazx QaI QB1 QTr Qaq Qas QaQ Qad QaW.

Open Scope N_scope.

Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation table_set:=(Yh guestFn_htab_set).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem Yikr {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
YB bo 72 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&BlockRows&TxRows&WarmRows&Group&Distinct&Bounds).
destruct(Y0H en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(YyS s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
assert(Own:YS bs pl rows n bo arr tx log builder fence first bo 72)
by(left;left;right;right;right;left;left;right;left;auto).
destruct(Bounds _ _ Own)as(Low&Len&Top).
exact(Ykj s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run bo 72 a
Low ltac:(lia)ltac:(lia)((proj1(Yfg _ _))Apart _ _ Own)
Cell).
Qed.

Theorem Yiks {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
w2n log+YJ<=w2n bo ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
YB bo 72 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Below Visit Run Cell.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&_&_&_&_&_&_&_&Bounds).
destruct(YW7 en s tx(proj1 Map)Visit Ts)as(tab&key&_&Slot&T&K).
destruct(Yect clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside&last&v&Seen&Eval&End&Live&Table&Key&Fields&Keep&
hp&stop&Heap&Stop&Align&Span&BsG&TxG&Domain&Byte&Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(AtField:Yj inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(YyS inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next&row&Next&Hi&Address&_&Ready&Apart).
subst tab.
assert(Own:YS bs pl rows n bo arr tx log builder fence first bo 72)
by(left;left;right;right;right;left;left;right;left;auto).
destruct(Bounds _ _ Own)as(Low&Len&Top).
assert(Disjoint:Yav(fun b len=>b=bo/\len=72)row).
{ intros b len b' len' [-> ->]Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YvG inside last row next v Ready(proj1(path_mapped _ _ _ _ Map Seen))Table Eval a
(Yd4u row bo 72 a Disjoint Cell)).
unfold YB in Cell;apply Writes;[left;lia|lia].
Qed.
End Qcdm.

Module Qcdn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbg QY QT Qah QSg QbLd Qcdl Qax QdI QaC QQ Qa8 Qdv Qe8 QdW QGU Qaf Qao QacM QJ QeI Qac Qag Qcdm QaI QN Qaq Qaz QbLi Qby Qee Qam QlF QaW QB9.
Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation sk_make:= (Yh guestFn_sk_make).

Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qdv.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(YaG Y9f in_clear)(functions guestAst)=true/\
reached_prefix_check Y9f in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.

Theorem Yikt {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
w2n(YE bs)+64<=w2n bo ->w2n log+YJ<=w2n bo ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
forall a,YB bo 72 a ->memory t a=memory en a.
Proof.
intros R Map Ready Reads Floor Links Order Sk Before After Log Cap Buffer Below Run0 a Cell.
set(buf:=YE bs)in*.
destruct(Yfuj en t ret(proj1 Map)Run0)
as[Early|(caller&z0&last&value&At&Seen0&Entry&Eval&Exit)].
- exact(f_equal(fun d=>fst d a)Early).
- assert(Key:forall z,reached clear_storage en sk_make z ->FLOOKUP(globals z)sk_key=Some(ValWord buf)).
{ intros z Rz;destruct clear_record_checks as(_&_&ClosedSk&RootSk).
exact(eq_trans(proj2(Yak _ _ ClosedSk _ _ _ _(proj1 Map)RootSk Rz))Sk). }
set(P:=fun z:state 64 F=>memory z a=memory en a).
assert(Same:forall u v,Yy v=Yy u ->P u ->P v).
{ intros u v Data Old;unfold P in*;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed&Check).
assert(Prefix:P caller).
{ refine(reached_prefix_sound Y9f in_clear clear_prefix_leaf clear_prefix_call clear_storage en P
Same _ _ Closed clear_storage Check en YH5 caller(proj1 Map)(reached_root _ _)eq_refl At eq_refl).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(Ydk _(@YbQ F 10)p Good u v out
(YP _ _(proj1 Map)_ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(YP _ _(proj1 Map)_ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in*.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
pose proof Call as(vs&Args&Lookup&Tick).
destruct clear_prefix_decls as(SetDecl&KeyDecl&SetQuiet&KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+rewrite Code in Lookup;refine(Same u v _ Live).
exact(@YbQ F 10 f Pure vs body ls rt Lookup z v out Code Run).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(YcF u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(rv& ->).
pose proof(Yai u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
pose proof(proj1(YfuZ en u p(strlit "htab_set")args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
assert(Rz:R z)by exact(YzE u z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
unfold P;rewrite(Yikr en z v bs pl rows n bo arr tx log builder msg fence first rv a Map Rz AtBody Run Cell);exact Live.
+unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(YcF u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(rv& ->).
pose proof(Yai u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(Yjp z v buf rv Code(Key z AtBody)
ltac:(pose proof(w2n_lt bo);lia)Run)as(_&Words).
unfold P;rewrite Words.
*exact Live.
*right;unfold YB in Cell;lia. }
destruct(YfuZ en caller YH5(strlit "jdel")Y6f
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links At
ltac:(split;reflexivity)eq_refl)as(Tables&_&_&_&Whole&_).
assert(TablesZ:R z0)by exact(YzE caller z0 bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Tables).
assert(Outer:Yj z0 tx 32=Yj en tx 32).
{ change(Yj(Yl z0)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym3 en z0 clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen0)as Binding.
assert(J:FLOOKUP(globals z0)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z0)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
change(memory(Yl t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(Yiks en z0 last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Below Seen0 Eval Cell).
change(memory(Yl z0)a=memory en a);rewrite Entry;exact Prefix.
Qed.
End Qcdn.

Module Q8F.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QY QT QbLh QbLW QbLX QbLd QaC QQ Qa8 QGU QeI Qac Qag QaI QN Qaq Qaz QbLi Qby QaQ Qee QlF QaW QB9.

Import Q3u QwQ Qcdn Q2T QZ Qar Qab QbLj Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).


Definition Yiku {F}(s:state 64 F):=
forall bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
YbW s bs tx/\YbY s tx/\
(forall spec,List.In spec tx_rows ->YfW s tx spec).

Theorem Yikv {F}(s t:state 64 F)bo saved ret:
mapped s ->Yikp s bo ->Yiku s ->
evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
Y5s bo saved s ->Y5s bo saved t.
Proof.
intros M(bs&pl&rows&n&arr&tx&log&buf&msg&fence&first&Tables&Before&After&Gap&J&Cap&Order&Key&Buffer)
Fields Run(Group&Slot).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Fields bs tx Bs Ts)as(Reads&Floor&Links).
pose proof(Yikl s bo hp Group Ptr)as Fit.
split.
- exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;split.
+exact(Yikb s t clear_storage _ log(proj1 M)eq_refl Run J).
+exact(proj1(Yfuk s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ret
M Tables Reads Floor Links Order Key Before After J Cap Run)).
- unfold Yj;rewrite(Yikt s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ret
M Tables Reads Floor Links Order Key Before After J Cap Buffer Gap Run);[exact Slot|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Q8F.

Module Qcdo.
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
Import alignment.
Import Qiz QY QT QagO QQ Qab Qaf Qao QJ Q3b Q2T QwQ Qcdj Qbo Qa7 QN Qa2 Qam Q8F.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).

Definition credit_live {F} bo(s:state 64 F):=Yikc s bo/\Yiku s.

Definition Yikw {F}(s:state 64 F)bo:=
forall site u args ps sh val last,
lreach Yeu s site u ->YN site(strlit "create_ether")args ->
QJ.entry_call u(strlit "create_ether")args credit_body ps sh ->
let entry:=set_locals ps(dec_clock u)in
evaluate(credit_body,entry)=(Some(panSem.Return val),last) ->
Yikc entry bo ->Yiku u ->
Y5s bo(Yj entry bo 32)last/\Yiku last.

Local Lemma Yikx:exists pars,FLOOKUP Yi(strlit "create_ether")=Some(pars,(credit_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem joint_return {F}(s:state 64 F)bo:
mapped s ->Yikw s bo ->
forall site u args body ps sh val last,
lreach Yeu s site u ->YN site(strlit "create_ether")args ->
QJ.entry_call u(strlit "create_ether")args body ps sh ->
evaluate(body,set_locals ps(dec_clock u))=(Some(panSem.Return val),last) ->
credit_live bo u ->Y5s bo(Yj u bo 32)last/\Yiku last.
Proof.
intros M Leaves site u args body ps sh val last Visit Here Enter Run(Group&Fields).
pose proof(Yac _ _ _ _ Visit)as At.
pose proof Enter as(xs&_&L&_).
destruct Yikx as(pars&Fn).
pose proof(Yai u _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ At)Fn L)as ->.
set(entry:=set_locals ps(dec_clock u))in*.
pose proof(Yikd u entry bo eq_refl eq_refl eq_refl Group)as Initial.
exact(Leaves site u args ps sh val last Visit Here Enter Run Initial Fields).
Qed.
End Qcdo.

Module Qcdp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import QaB QY Qah QU QIZ QafN QaT Qaf9 Qfz QbWe Qa9 QafA QaYk Qbk QaY QaGI QbWZ QdR Qel Qaf QaYz QJ Qaa QN Qb1O QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem Yiky input ctxt s0 k before st raw q t bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yn5 before ->
reached QG.entry_call start YbxL st ->Ya st(strlit "raw")raw ->
reached Yn5 before q t ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
w2n(raw+n2w 32)%w+27<=w2n bs.
Proof.
intros D start At Rst Raw To Name.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0060.QafN.header_before_execute as(Unique&Closed&Good&Bad&Outside&Safe).
destruct(Yfm _ _ _ Closed _ _ _ _ C Good Bad At)as(p&h2&Mark&To2&Path).
pose proof(Yc5 YcyK _ _ _ _ C To2 Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(YP _ _ C _ _ To2)as Ch.
destruct location_keys_checked as(_&_&Names&_).
rewrite(proj2(Yak _ _ Names _ _ _ _ Ch
(eq_refl:keeps_key(strlit "bs")Ydj YxJ=true)
(Yn _ _ _ _ _ _ Path To)))in Name.
destruct(YeF _ _ _ _ _ _(proj1 header_scan_checked)C To2)as(u&Site&Route).
destruct(Yejb input ctxt s0 k u D Site)as(si&pl&block&Si0&O&P&B&Fl0&Rows).
pose proof Rows as(_&arr&n&Arr&Count&Bound&_).
destruct(header_binding_scan_data u h2 pl arr n(YP _ _ C _ _ Site)P Arr Count ltac:(lia)Route)as(_&Mem&G&_&_&Loc).
destruct(Ycxq input ctxt s0 k u D Site)
as(i&payload&fin&b&_&Si1&Pl1&_&_&Room&Gap&_&_&Bg&Limit).
unfold Ya in Si1,Pl1;rewrite Si0 in Si1;injection Si1 as<-;rewrite P in Pl1;injection Pl1 as<-.
rewrite G,Bg in Name;injection Name as<-.
assert(Si:Ya h2(strlit "si")si)by(unfold Ya;rewrite Loc;exact Si0).
assert(Obj:memory h2 si=Word pl)by(rewrite Mem;exact O).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yf0,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YgOq start st C Rst)as(en3&si3&pl3&raw3&En3&Si3&P3&R3&Raw3).
unfold Ya in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(YdSI start en3 C En3)as(h3&ls3&rt3&To3&Act3&Eq3).
pose proof(YgPL start h3 h2 C To3 To2)as ->.
destruct(YpX h2 _ _ _ _ _ _ _ _[ValWord si] (YP _ _ C _ _ To2)Fn Act3 Ar)as(_&Bd3);subst en3;subst ls3.
unfold Ya in Si3;cbn[set_locals locals]in Si3;injection Si3 as E3;subst si3.
unfold Yj in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(YgPM input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' &R' &FrontRaw&G').
rewrite R' in R3;injection R3 as ->.
clear - G' Room Gap Limit;lia.
Qed.
End Qcdp.

Module QQn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QU QbE6 QaT Qao QJ Q3b Qa7 QN Qa2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import List.
Import ListNotations.
Import extra.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Definition sender_operand:exp 64:=Var Local(strlit "sender").
Definition Yikz:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)]).
Definition Yil0 name:exp 64:=
panLang.RStruct[RField 1(Var Local(strlit name));RField 2(Var Local(strlit name));
RField 3(Var Local(strlit name));RField 4(Var Local(strlit name))].
Local Example credit_sites:
collect_sites Yikf Yeu=
[Yike[sender_operand;Yil0 "gra"];Yike[Yikz;Yil0 "tf"]].
Proof. vm_compute;reflexivity. Qed.

Lemma Yil1 {F}(s:state 64 F)e amt ps sh(P:word 64->Prop):
code s=Yi ->
QJ.entry_call s(strlit "create_ether")[e;amt]credit_body ps sh ->
(forall key,eval s e=Some(ValWord key) ->P key) ->
exists key,Ya(set_locals ps(dec_clock s))(strlit "addr")key/\P key.
Proof.
intros C(vs&Args&L&_)Provide.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s e)as[v|]eqn:V;[|discriminate Args].
destruct(eval s amt)as[w|]eqn:W;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Test in L;[injection L as Eps Er;subst ps sh|discriminate L].
apply Bool.andb_true_iff in Test as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys Shape Tail];subst x y xs ys.
destruct v as[[key]|fs|ty fs];try discriminate Shape.
exists key;exact(conj eq_refl(Provide key eq_refl)).
Qed.
End QQn.

Module QRE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QU QbE6 QaT Qao QJ Q3b Qa7 QN Qa2 QQn QcH QdZ Qag QmE QD6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import List.
Import ListNotations.
Import extra.

Local Definition sender_site:=Yike[sender_operand;Yil0 "gra"].

Local Definition Yil2(p:prog 64):bool:=
match p with
|Seq _(Seq(Call _ f(Var Local k::_))_)=>bool_decide(f=strlit "create_ether") &&bool_decide(k=strlit "sender")
|_=>false end.

Local Example sender_order:collect_sites Yil2 Yeu=[].
Proof. vm_compute;reflexivity. Qed.

Lemma YgfB {F}(s v:state 64 F)args next rest:
lreach Yeu s(Seq(Yike args)(Seq(Yike next)rest))v ->
sender_site<>Yike next.
Proof.
intros Site Eq;unfold sender_site,Yike in Eq;injection Eq as<-.
pose proof(QbE6.selected_lexical_site _ _ _ _ _ Site
(eq_refl:Yil2(Seq(Yike args)(Seq sender_site rest))=true))as InSite.
rewrite sender_order in InSite;contradiction.
Qed.




Definition credit_address {F}(s:state 64 F)(key:word 64):=
forall bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
w2n key+27<=w2n bs+80 \/exists msg fence first,YiF s bs tx msg fence first key.
End QRE.

Module QGP.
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
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.

Import panSem.
Import panProps.
Import list.
Import Qc6 QaB QbWY Qgx QY Qah QbC Qau QFP QbWf Qaj QaM QbXA QQ Qai Qaf QJ Qpp Qcdp QqU QQn QRE Qaa QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q4B QIZ Qab.
Definition Yil3 {F}(start:state 64 F)lower:=
Yhrr start lower/\ Yey3 start lower.

Definition Yil4 {F}(en u:state 64 F):=
forall env,FLOOKUP(globals en)(strlit "be")=Some(ValWord env) ->
Yj u env 32=Yj en env 32.
End QGP.

Module Qzk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaY Qbx QQ QSz Qbv Qaf QJ QcGn QGP QahE Qa7 Qaa QN QG QSE Qam QiK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import List.
Import ListNotations.

Local Example settled_scope:route_root_checks[binding_tail](YaeN "used_before_refund")Yal=true.
Proof. vm_compute;reflexivity. Qed.

Definition Yil5 {F}(start en site:state 64 F)bo arr pl rows n bs ws:=
YkF bo arr pl rows n bs(fun c=>c=ws)site/\
Yhot start site bo arr pl rows n bs ws/\
YjN site bs bo/\Yil4 en site.

Lemma Yil6 {F}(start en s:state 64 F)lower:
mapped start ->reached QG.entry_call start Yal en ->
reached Yal en Yeu s ->lower<=clock s ->
exists site ls ret val,
reached Yal en YcS site/\lower+1<=clock site/\
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One/\
evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return val),ret) /\
lower<=clock ret/\s=set_var(strlit "out")val(set_locals(locals site)ret).
Proof.
intros M R Site Time.
destruct(YdZP _ _ _ _ _ _ _ _ settled_output_route settled_scope(proj1 M)R Site)
as(c&At&q&u& [= <-] &Edge&_& <-).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ R At))as C.
destruct(Yl4 _ _ _ _ _ _ _ _ c u settled_output_route C Edge)
as(pc&ls&rt&val&z&Entry&Returned& ->).
pose proof Entry as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate Look].
pose proof(evaluate_clock _ _ _ _ Returned)as T;change(clock z<=clock c-1)in T;change(lower<=clock z)in Time.
exists c,ls,z,val;split;[exact At|split;[lia|exact(conj Entry(conj Returned(conj Time eq_refl)))]].
Qed.
End Qzk.

Module Qcdq.
Import QRr QLh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import ffi.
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
Import ListNotations.

Import QmY QY QU Qcd9 Qan QZ Qaj QaO QQ Qab Qai QJ QyG Qcdo Qcdj Qcdi Qyb QVc Qa7 Qaa QN QG Qad QcJL Qam Qd0 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.







Import QGP Qzk.
End Qcdq.

Module Q9a.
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
Import Qdw Qb5 Qgx QY QT Qah Qcd9 Qcc Qdq Qcr QZ Qaj QaM Qc2t Qb60 QQ QLW Qab Qai Qaf QJ Qac QqU Qaa QN QG Qc2I Qc2Q QbO QL2 QcHF QTl Qev.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Definition Yil7(start:state 64 HostMemory.HostMemory)lower bo:=
forall call u ls fin rv args,let sys:=set_locals ls(dec_clock u)in
((call=Yj2/\reached QG.entry_call start YaV u) \/
(call=Ygr/\ exists b z,reached QG.entry_call start YaV b/\
evaluate(Yj2,b)=(None,z) /\reached YkH b Yjl u/\
Yl u=Yl z/\clock u<=clock z)) ->
call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args ->
Yyv args u sys ->
reached QG.entry_call start call u ->reached call u body sys ->
Yl sys=Yl u ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
YPy start sys lower(bo+n2w 32)%w/\
forall v w,reached body sys Yfc v ->
evaluate(Ybo,v)=(None,w) ->Yj w bo 32=Yj v bo 32.
End Q9a.

Module Qcdr.
Import QRr QLh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import words.
Import asm.
Import alignment.
Import Qab QcFe Qaa QZ Qdi Qb1J Qb1I QrZ QbX2 Qgx Qah QY QeJ Qb5 Qb0 Qka QU Qcc Qau QEH QpN Qjd Qan QcFx QcEs QcEr Qaj QaM QaC Q9A QPB QcFo QaN QQ QcEV QpR Qai Qn1 Qc1 QJ QWP Qa7 QN QG Qaz Qad Qam QiK QiE Qb2s QcER QcEQ QHa Qae Q1M Qlz QCA.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import Qzk QcH5 QSE QBP.
Theorem Yil8 input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkF bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbP first bo arr pl rows n bs ws ->Y72 start first bs pl rows n bo arr ->
Yn4 start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->Yf3 first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->Yf3 first bo arr pl rows n bs ws u ->Yf3 first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter/\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start Yal pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeB Yd9 e(Yde false)mid ->lower<=clock e ->
caller_path Ylc Yjz a Yd9 e ->caller_path Ylc Yjz a(Yde false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YSZ e) ->
forall en sc,reached QG.entry_call start Yal en ->reached Yal en YcS sc ->lower<=clock sc ->
YiMt start en sc lower bs arr/\
(88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->
YjN en bs bo ->Yil5 start en sc bo arr pl rows n bs ws) /\
inv sc/\YMW start sc bo arr pl rows n bs ws bo/\
(FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
w2n(YE bs)+52<=w2n bo ->Yj sc bo 32=Yj en bo 32).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
assert(EnvS:forall pre mid e,reached QG.entry_call start Yal pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeB Yd9 e(Yde false)mid ->lower<=clock e ->
Yhlo e bs pl rows n bo arr bo/\YSZ e/\Yg5M e bs/\Yhlq e lower).
{ intros pre mid e Rpre _ Fresh Path Time.
exact(Yhou input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
}
intros en sc Ren Visit TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct receipt_index_checks as(Ex&Check&_).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Ren))Visit eq_refl)as Way.
rewrite Yh9W in Way.
destruct(Y0F _ _ _ _ _ _ Way Yh9X)as(mid&Fresh&Route).
pose proof(Yh9V YNY Ym0 _ _ _ _ Route Yh9Y Yh9a)as Path.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(Yexf start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YUO start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(_&InvSite&_&e&PathE&TimeE&FrameE&_&Older&RowFrame&Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot&RS&IR&Cnt).
split.
{ destruct(Yqe input ctxt s0 k b lower D U P TimeB Beacon)as(other&hdr&block&count&_&_&Sp&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
assert(Fsite:reached QG.entry_call start Qc1.fresh_tx_call en)
by(eapply reached_child;[exact Ren|apply seq_left_run]).
destruct(YekQ start en mid lower bs pl rows n bo arr ws M B U P
ltac:(lia)Fsite Fresh(proj2 Ien ws eq_refl)Rows)as(Keep&Gap).
refine(YiMu input ctxt s0 k en mid e sc first lower bs pl rows n bo arr ws(fun c=>c=ws)
D U P _ Path _ RowFrame).
{
assert(LowCell:forall c,c=ws ->w2n c+8<=w2n bs)by(intros c ->;exact Low).
exact(conj Ren(conj Fresh(conj PathE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed(conj Sp
(conj(ex_intro _ ws eq_refl)(conj LowCell(conj Ien(conj(eq_trans Keep Word)Gap))))))))))))). }
exists en,mid;refine(conj Ren(conj Fresh(conj PathE(conj Path(conj TimeE(conj _(conj FrameE Older))))))).
exact(Yhxf input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Ren Fresh PathE TimeE Mf Catalog Receipt Seed Sp Low Ien(eq_trans Keep Word)Gap). }
split.
{ intros Bs88 KeyLo KeyBound Gap.
destruct(Yhrp input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu) (fun iter Ti Ri=>proj1(Spans iter Ti Ri))
Ren Fresh PathE TimeE Mf Seed Low Sponge Bs88 KeyLo KeyBound BoArr Gap)
as(GapE&Interval&env&hp&KeepE&Floor&Fit&Hp&_&Loc).
split;[exact InvSite|split;[split|split]].
- exact(Cat(YE bs)ltac:(lia)ltac:(lia)
(conj(Yhlp e bs pl rows n bo arr Interval)(conj RS IR))Cnt ws eq_refl).
- exact(proj2(proj2(Loc _ _ Visit))).
- exact(RowFrame _ GapE).
- intros other Named;rewrite(proj1(Loc _ _(reached_root _ _)))in Named;injection Named as<-.
exact(eq_trans(Older _ _ Hp Floor Fit)KeepE). }
split;[exact InvSite|].
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|].
intros Bo Key.
destruct(Yhoa input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu) (fun iter Ti Ri=>proj1(Spans iter Ti Ri))
Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)as(_&_&Kept&_).
assert(Re:reached Yal en Yd9 e).
{ rewrite Yh9W;eapply Yn;[|exact(cut_path_reaches _ _ _ _ _ PathE)].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(YdKI _ _ start e lower environment_after_block M B U P
(Yn _ _ _ _ _ _ Ren Re)TimeE)as(out&hp&NameE&Hp&Front&Floor).
rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Men)
(eq_refl:keeps_key(strlit "bo")Ynq Yal=true)Re)),Bo in NameE;injection NameE as<-.
pose proof Receipt as(pub&rcs&count&_&_&_&_&Rcs&End&_).
assert(Offset:w2n(bo+n2w 32)%w=w2n bo+32)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
unfold Yj;rewrite(Older hp(bo+n2w 32)%w Hp ltac:(lia)ltac:(lia));apply Kept;lia.
Qed.
End Qcdr.

Module Q4d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qcc Qre QVr QeQ Qwt Qrm QmK Qb0 Qam QcH QY Qad QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaM Qai QaV QeD Qcr Qd6 QaS QuB Qem Qdf QqK Qac QPl Qbo Qay Qdb Qbl Qdq Qev Qdw Qc1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import Qlz Qre QoG QgE Qbd QbA Qcj Qas Qbt Qdc Qnl Qic Qaq QaO.

Import Qb9 Qant Qg6 QjI Qa5 Qbj QeP QaQ Qoh Qcl QaW Qbb.
Import lemmas.
Lemma Yil9 {F}(s t:state 64 F)bs pl rows n bo arr c hp top:
YbP s bo arr pl rows n bs c ->Yo s hp ->Yo t top ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->Y6H s t hp bs ->
YcG s bs ->YcG t bs.
Proof.
intros((_&PlLo&PlEnd&_) &_&Ix&_)H T Grow Dom Byte Keep(h1&item&P& (D&Cell) &R&W).
destruct Ix as(h&log&buf&items&r&Ptr&_&_&_&_&_&Bind&Group&_&Bounds&_).
unfold Yo in H,Ptr,P;rewrite H in Ptr,P;injection Ptr as<-;injection P as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ _ Bind In)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q items)by(rewrite ListEq;apply in_elt).
destruct(proj1 Group q I)as(Fresh&Apart).
pose proof(YaQ s hp q Fresh)as Ready.
assert(E:item=q).
{ apply(Ya7 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaF record_offset]in Q;congruence. }
subst item.
exists top,q;split;[exact T|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- unfold Yj in*;rewrite Keep;[exact Cell| | |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(Yqr t hp top q Grow);apply(Yep s t hp q R Dom Byte).
intros b len x Seg[L End].
pose proof(Yda s hp q b len Fresh Seg)as(Lower&Roof).
pose proof(Apart bs 80 b len(or_introl(conj eq_refl eq_refl))Seg)as A.
pose proof(proj1 Fresh);unfold YU in A;unfold sourceBase in*;apply Keep;lia.
Qed.
End Q4d.

Module Qcds.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QG QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK Qxr.
Open Scope N_scope.

Import QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.


Import Qb5 Qdw QIb QSE Q4d Qg6 QdS.
Import finite_map.

Import Qdq Qpp QcD QRd QcHC Qbr Qag Qb5 Qev QTM Qka QaN.
Import string.
Import mlstring.
Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->
exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

 

Theorem YilA(start b initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(Q:state 64 HostMemory.HostMemory->Prop):
let J:=fun s=>mapped s/\YbP s bo arr pl rows n bs ws/\Q s in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
(forall u v,Yl v=Yl u ->Q u ->Q v) ->
(forall u v,reached QG.entry_call start Qc1.fresh_tx_call u ->
lower<=clock u ->evaluate(Qc1.fresh_tx_call,u)=(None,v) ->
YbP u bo arr pl rows n bs ws ->Q u ->Q v) ->
(forall u v,mapped u ->evaluate(YsW,u)=(None,v) ->
YbP u bo arr pl rows n bs ws ->Q u ->Q v) ->
reached QG.entry_call start YaV b ->J b ->
(forall bret,evaluate(Yj2,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) ->
(forall h hret,reached YkH b Yjl h ->
(exists z,evaluate(Yj2,b)=(None,z) /\clock h<=clock z/\Yl h=Yl z) ->
evaluate(Ygr,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->
reached QG.entry_call start(Seq Yek Yfp)initial ->lower<=clock initial ->J initial.
Proof.
intros J M B U P Frame Fresh Anc R Jb BeaconJ HistJ Site Time.
assert(Same:forall u v,Yl v=Yl u ->J u ->J v).
{ intros u v E(Mu&C&G);split;[change(mapped(Yl v));now rewrite E|split].
- exact(YyP u v bo arr pl rows n bs ws Mu E C).
- exact(Frame u v E G). }
destruct(YMP start initial M Site)as(b0&At&Path).
assert(E0:b0=b)by(exact(YfG start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(Ytx _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path YlG(Seq Yek Yfp)initial(Seq Yj2 YoU)b)in Way.
destruct(YxO YlG _ initial b Yj2 YoU eq_refl Way)as(bret&Beacon&NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration YlG _ initial bret(strlit "lasth")One YcvK(Seq YC4 Yjl)eq_refl NextB)as(val&Arg&Valid&More).
destruct(YxO YlG _ initial _ YC4 Yjl eq_refl More)as(h&Hash&History).
change(caller_path YlG(Seq Yek Yfp)initial(Seq Ygr YhJ)h)in History.
destruct(YxO YlG _ initial h Ygr YhJ eq_refl History)as(hret&Run&Tail).
assert(Rb:reached YkH b YoU bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached YkH b Yjl h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached YkH b YhJ hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:Yl h=Yl(set_var(strlit "lasth")val bret)).
{ exact(YB9(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))
(set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(BeaconJ bret Beacon ltac:(lia)Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh(ex_intro _ bret(conj Beacon(conj(ltac:(lia):clock h<=clock bret)SF)))Run ltac:(lia)Jh)as Jhret.
refine(proj2(Yhs5 _ b initial _ _ _ J Same _ Tail history_tail_checked(YP _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(Yn _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(Yexo p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as(Mu&C&G);split;[exact(YQ _ _ _ _ Run1 Mu)|split].
+exact(YeCS start u v lower bo arr pl rows n bs ws M B U P ltac:(lia)Visit Run1 C).
+exact(Fresh u v Visit ltac:(lia)Run1 C G).
- destruct Old as(Mu&C&G);split;[exact(YQ _ _ _ _ Run1 Mu)|split].
+exact(YeaN u v bo arr pl rows n bs ws Mu Run1 C).
+exact(Anc u v Mu Run1 C G).
Qed.
End Qcds.

Module Qcdt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QcM Qol Qb0 QY Qah Qcc QoG QUV QmP Qax Qan QQ QpR Qai Qaf QJ Qac QeW QMx QN Qas QG Qm1 Qad Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YilB(start s t:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr c rv:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Ynk s ->evaluate(Ynk,s)=(Some(panSem.Return rv),t) ->
YbP s bo arr pl rows n bs c ->YdV start s bs arr ->YdV start t bs arr.
Proof.
intros M B U P Cut At Run C(hp&world&item&Ptr&Work&Cache&Place&Gap).
pose proof C as((_&PlLo&PlEnd&_)&_&(h&log&buf&items&r&H&_&_&_&_&_&_&_&_&Bounds&_) &_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as Bound.
destruct(YeCM start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)At H ltac:(lia)Run)
as(top&Top&Grow&Limit&Older&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof Work as(Low&_).
pose proof(YkU s h world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
exists top,world,item;refine(conj Top(conj Work(conj _(conj _ _)))).
- refine(Yis s t h top world item Cache Grow _ Dom Byte _).
+exact(Yap(strlit "ws")Ynj(proj1 decoder_keeps_ws)(Ynk,s)(YP _ _(proj1 M)_ _ At)ltac:(vm_compute;reflexivity)_ _ Run).
+intros b len a Reg[L R];specialize(Fit b len Reg);apply Older;lia.
- destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Older;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(proj2(YekR s t bs pl rows n bo arr c h _ C H Dom Byte Older Sep)).
Qed.

Definition YilC(start first:state 64 HostMemory.HostMemory)bo arr pl rows n bs ws s:=
Yf3 first bo arr pl rows n bs ws s/\YdV start s bs arr.

Lemma YilD(start first:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws en:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->
YilC start first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->YilC start first bo arr pl rows n bs ws u ->
YilC start first bo arr pl rows n bs ws v) ->
reached QG.entry_call start Yal en ->lower<=clock en ->YilC start first bo arr pl rows n bs ws en.
Proof.
intros M B U P Seed Body At Cut.
set(I:=YilC start first bo arr pl rows n bs ws).
assert(Frame:forall u v,Yl v=Yl u ->I u ->I v).
{ intros u v E(G&Cache);split.
- exact(Yexe first bo arr pl rows n bs ws u v E G).
- change(YdV start(Yl v)bs arr);rewrite E;exact Cache. }
refine(YehA start lower I Frame _ Body en M At Cut Seed).
intros u v rv Site Run T((Mu& [Out Cat] &Word&Rows) &Cache).
split;[|exact(YilB start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Cache)].
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(YekV start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Rows)as(E&End).
split;[exact(YQ _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
- exact(YeaO start u v lower rv bo arr(n2w 0)M B U P ltac:(lia)Site Run Out).
- intros c C;exact(YeCQ start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
Qed.
End Qcdt.

Module Qcdu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qb5 Qb0 Qka QT Qcc Qau QIb Qaj QaM QQ QpR Qai QJ QND Qcdt QeW QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YilE(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:=
let guard:=Yf3 b bo arr pl rows n bs ws in
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->lower<=clock init ->
guard init ->YdV start b bs arr ->YdV start init bs arr) /\
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->YdV start u bs arr ->YdV start v bs arr).
End Qcdu.

Module Qcdv.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qcds Qdw Qb5 Qdq Qev QQ QpR Qai QJ Qac QqU Qcdu QeW QtY QG Qam.
Open Scope N_scope.

Import finite_map.

Import string.
Import mlstring.
Local Opaque evaluate guestAst.

Definition YilF(b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:=
let guard:=Yf3 b bo arr pl rows n bs ws in
(forall z,evaluate(Yj2,b)=(None,z) ->lower<=clock z ->guard z) /\
(forall h v,reached YkH b Yjl h ->
(exists z,evaluate(Yj2,b)=(None,z) /\clock h<=clock z/\Yl h=Yl z) ->
evaluate(Ygr,h)=(None,v) ->lower<=clock v ->guard h/\guard v).

Definition YilG(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:=
let guard:=Yf3 b bo arr pl rows n bs ws in
let Q:=fun s=>YdV start s bs arr in
(forall z,evaluate(Yj2,b)=(None,z) ->lower<=clock z ->guard b ->guard z ->Q b ->Q z) /\
(forall h v,reached YkH b Yjl h ->
(exists z,evaluate(Yj2,b)=(None,z) /\clock h<=clock z/\Yl h=Yl z) ->
evaluate(Ygr,h)=(None,v) ->lower<=clock v ->guard h ->guard v ->Q h ->Q v) /\
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->Q u ->Q v).

Theorem YilH(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->
w2n bs<=w2n arr ->Yf3 b bo arr pl rows n bs ws b ->
YilF b lower bo arr pl rows n bs ws ->
YilG start b lower bo arr pl rows n bs ws ->YilE start b lower bo arr pl rows n bs ws.
Proof.
intros M B U P R Before Gb(Beacon&Hist) (BeaconStep&HistoryStep&Tx).
split;[|exact Tx].
intros initial Site Time _ First.
refine(proj2(proj2(YilA start b initial lower bo arr pl rows n bs ws
(fun s=>YdV start s bs arr)M B U P _ _ _ R
(conj(proj1 Gb)(conj(proj2(proj1(proj2 Gb))ws eq_refl)First))_ _ Site Time))).
- intros u v E C;change(YdV start(Yl v)bs arr);rewrite E;exact C.
- intros u v Visit T Run C;exact(YiLs start u v lower bo arr pl rows n bs ws M B U P T Visit Run C Before).
- intros u v Mu Run C;exact(YiLr start u v bo arr pl rows n bs ws Mu Run C Before).
- intros z Run T(_&_&Cache);pose proof(Beacon z Run T)as G.
exact(conj(proj1 G)(conj(proj2(proj1(proj2 G))ws eq_refl)(BeaconStep z Run T Gb G Cache))).
- intros h v Rh Prior Run T(_&_&Cache).
destruct(Hist h v Rh Prior Run T)as(Gh&Gv).
exact(conj(proj1 Gv)(conj(proj2(proj1(proj2 Gv))ws eq_refl)(HistoryStep h v Rh Prior Run T Gh Gv Cache))).
Qed.
End Qcdv.

Module Qcdw.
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
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Q8v QlG QbA Qab QdV QbR.
Local Opaque evaluate guestAst.


Import Qboy Q2o Qc8G Qa5 Qaq Qas QbR.

Import Qc8H.
Theorem YilI(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):
w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start YoH s ->
Ya s(strlit "out")packet ->
evaluate(YoH,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Y7 s bs tx msg fence first owns ->
Yys s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
YLj s t.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Ytn hp).
{ unfold Ytn;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhRQ start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
destruct Catalog as(h&parts&records&zones&old&fresh&index&PH&Dir&_&_&_&_&_&
Name&_&_&Ix&_&_&_&_&_&_&DirGap&IndexGap).
unfold Yo in PH;rewrite H in PH;injection PH as<-.
refine(YhbC s t hp top index H Top(proj1 Span)Ix Name Dom Byte
(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))_).
intros b len a P0 Cell.
pose proof(proj2(Yda s hp index b len Ix P0))as End.
specialize(IndexGap b len P0);unfold YB in Cell;unfold YU in IndexGap.
apply Write;[lia|];intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qcdw.

Module Qcdx.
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
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Q8v QlG QbA Qab QdV QbR.
Local Opaque evaluate guestAst.

Theorem YilJ(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):
w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start YoH s ->
Ya s(strlit "out")packet ->
evaluate(YoH,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Y7 s bs tx msg fence first owns ->
Yys s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
forall bound,YdQ s dir(YPm bound) ->
YdQ t dir(YPm bound).
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own bound Reads.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Ytn hp).
{ unfold Ytn;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhRQ start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
destruct Catalog as(h&parts&records&zones&old&fresh&index&PH&Dir&_&_&_&_&_&
Name&_&_&Ix&_&_&_&_&_&_&DirGap&IndexGap).
unfold Yo in PH;rewrite H in PH;injection PH as<-.
refine(Yieb s t dir bound hp top parts records zones index Reads Dir Name Ix
(path_mapped _ _ _ _ M Site)Top(proj1 Span)Dom Byte
(Names _(or_intror(or_intror(or_introl eq_refl)))) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))_).
- intros b len Piece a Cell.
assert(Space:w2n b+len<=w2n hp/\YU b len packet(w2n stop-w2n packet)).
{ destruct Piece as[P0|P0].
- exact(conj(proj2(proj2(Ync _ _ _ _ _ _ Dir b len P0)))(DirGap b len P0)).
- exact(conj(proj2(Yda s hp index b len Ix P0))(IndexGap b len P0)). }
unfold YB in Cell;unfold YU in Space;apply Write;[lia|].
intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qcdx.

Module Qcdy.
Import Qcdw Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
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
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.

Theorem YilK(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):
w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start YoH s ->
Ya s(strlit "out")packet ->
evaluate(YoH,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Y7 s bs tx msg fence first owns ->
Yys s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
YdV start s bs arr ->
(forall hp world item,Yo s hp ->YbU s hp world item ->
forall b len,YZ item b len ->~YB b len(packet+n2w 40)%w) ->
YlK s dir ->YE4 s bs ->YhcQ s bs arr packet ->Yigz t bs arr/\YlK t dir/\
((forall tab,FLOOKUP(globals t)(Yag true)=Some(ValWord tab) ->
w2n tab+88<=w2n packet) ->YE4 t bs/\forall key,YhcK s bs arr packet key ->YhcL t bs arr key) /\
(forall key,(forall w q,YaC s w q ->YiV bs key q) ->
forall h w q,Yo t h ->YbU t h w q ->YiV bs key q).
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own(h&world&item&Ptr&Work&Cache&Place&Gap)Apart Seed Header Registry.
pose proof(YilI start s t lower rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns
Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own)as MarkIx.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Ytn hp).
{ unfold Ytn;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhRQ start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(YkU s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Small;apply Write;[lia|intros ->;rewrite Yq in Small by(pose proof(w2n_lt hp);lia);lia]. }

assert(Initial:sourceBase<=w2n world).
{ refine(N.le_trans _ _ _ _ Low);vm_compute;discriminate. }
assert(After:YbU t top world item).
{ refine(Yis s t hp top world item Cache(proj1 Span)_ Dom Byte _).
- exact(Yap _ _(proj1 decoder_keeps_ws)(YoH,s)
(YP _ _(proj1 M)_ _ Site)YiPq _ t Done).
- intros b len a Reg Cell;specialize(Fit b len Reg).
destruct Reg as[(-> & ->)|Seg];[apply Early;unfold YB in Cell;lia|].
apply Write;[unfold YB in Cell;lia|intros E;subst a;exact(Apart hp world item H Cache b len Seg Cell)]. }
pose proof Catalog as FullCatalog.
destruct Catalog as(h&parts&records&zones&old&fresh&index&PH&Dir&_&_&_&_&_&
Name&_&_&Ix&_&_&_&_&_&_&DirGap&IndexGap).
unfold Yo in PH;rewrite H in PH;injection PH as<-.
assert(LiveS:YaC s world item).
{ exists hp;exact(conj H(conj Al(conj Max(conj Initial Cache)))). }
split.
{ refine(Yih1 start s t lower packet hp rv bs arr world item M Base U P Site Out H Valid Done Cut ltac:(lia)LiveS _ _ Registry).
- exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))).
- intros other bound Reads.
pose proof Reads as(_&_&_&_& (_&Tab&_) &_).
rewrite(proj1(proj2 Dir))in Tab;injection Tab as<-.
exact(YilJ start s t lower rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns
Sponge M Base U P Site Out Done Cut Tables FullCatalog Msg Ext Own bound Reads). }
split;[|split].
3:{ intros key Safe h w q _(World& (_&SlotQ) &_&_&Rq).
destruct After as(Wt& (_&St) &_&_&R).
rewrite Wt in World;injection World as<-.
assert(q=item).
{ refine(Ya7 t h top q item(YaQ _ _ _ Rq)
(YaQ _ _ _ R)_);rewrite St in SlotQ;now injection SlotQ. }
subst q;exact(Safe world item LiveS). }
2:{ intros EarlyIndex.
assert(New:YaC t world item).
{ exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))). }
split.
2:{ intros key Pending w q Q.
destruct(live_cache_unique t world item w q New Q)as(-> & ->).
refine(Pending t hp H(YhcE start s t lower packet hp rv M Base U P Site Out H Valid Done Cut ltac:(lia)EarlyIndex)
MarkIx(Names _(or_intror(or_intror(or_introl eq_refl))))_ Dom Byte Write world item LiveS).
intros p Hp;unfold Yo in Hp,Top;rewrite Top in Hp;injection Hp as<-;exact(proj1 Span). }
refine(YhcF start s t lower packet hp rv bs world item M Base U P Site Out H Valid Done Cut ltac:(lia)Header LiveS _ EarlyIndex).
exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))). }
refine(Yibx s t dir hp top parts records zones index world item Seed _ _ Dir Name Ix
(path_mapped _ _ _ _ M Site)Top(proj1 Span)Dom Byte
(Names _(or_intror(or_intror(or_introl eq_refl)))) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))_).
- exists hp;exact(conj H(conj Al(conj Max(conj Initial Cache)))).
- exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))).
- intros b len Piece a Cell.
assert(Space:w2n b+len<=w2n hp/\YU b len packet(w2n stop-w2n packet)).
{ destruct Piece as[P0|P0].
- exact(conj(proj2(proj2(Ync _ _ _ _ _ _ Dir b len P0)))(DirGap b len P0)).
- exact(conj(proj2(Yda s hp index b len Ix P0))(IndexGap b len P0)). }
unfold YB in Cell;unfold YU in Space;apply Write;[lia|].
intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qcdy.

Module Qcdz.
Import Q2r QXi Qv3 Q2Y QrN Qq8 QeG QcM QcL QnJ.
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
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import QCh Qcdy QYt Qm7 Qkp Qdf QbR QdV.
Local Opaque evaluate guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YilL(start sys:S)bs arr:=
exists before mark packet dir,reached body sys Yfc before/\
Ya before(strlit "out")packet/\evaluate(Ybo,before)=(None,mark) /\
YdV start mark bs arr/\YlK mark dir/\YE4 mark bs/\YhcQ mark bs arr packet/\
(forall buf,FLOOKUP(globals sys)YbA=Some(ValWord buf) ->
YhcK mark bs arr packet buf/\forall w q,YaC mark w q ->YiV bs buf q) /\
forall hp world item,Yo mark hp ->YbU mark hp world item ->
forall b len,YZ item b len ->~YB b len(packet+n2w 40)%w.

Theorem YilM(start sys fin:state 64 HostMemory.HostMemory)rv lower bs pl rows n bo arr cell:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->YPr sys fin rv bs pl rows n bo arr cell ->
YilL start sys bs arr ->YdV start fin bs arr/\Yigz fin bs arr/\exists dir,YlK fin dir/\
((forall buf tab,FLOOKUP(globals sys)YbA=Some(ValWord buf) ->
FLOOKUP(globals fin)(Yag true)=Some(ValWord tab) ->w2n tab+88<=w2n buf) ->
YhcM sys fin bs arr) /\
(forall buf,FLOOKUP(globals sys)YbA=Some(ValWord buf) ->
forall hp w q,Yo fin hp ->YbU fin hp w q ->YiV bs buf q).
Proof.
intros M Base U P Root Run Cut Sponge Merge(u&v&out&dir&Ru&Out&Ev&Cache&Layout&Header&Registry&Order&Apart).
destruct Merge as(before&mark&last&packet&tx&log&buf&directory&floor&msg&fence&tab&stop&
At&Packet&Inc&Mark&RetFrame&Geo&J&Early&Room&Ext&Rows&Output&Keep&Gr&Safe).
assert(u=before)by exact(YF3 sys u before(YP _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as<-.
unfold Ya in Out;rewrite Packet in Out;injection Out as<-.
assert(Visit:reached body sys YoH mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(YhE _ _ _ _ Inc);exact Packet).
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
assert(Ident:dir=directory).
{ destruct Layout as((_&_&_&_&_& (_&A&_) &_) &_).
destruct Safe as(_&_&_&_&_&_&_&_& (_&B&_) &_).
rewrite A in B;now injection B. }
subst dir.
split.
- change(YdV start(Yl fin)bs arr);rewrite RetFrame.
exact(YiPs start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P(Yn _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl))Cache Apart).
- destruct(YilK start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P(Yn _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl))Cache Apart Layout Header Registry)as(Saved&End&Storage&Key).
split;[exact(Yih0 last fin bs arr RetFrame Saved)|].
exists directory.
split;[exact(Yhcd last fin directory RetFrame End)|split].
{ intros Bound;apply(YhcO last fin sys sys bs arr RetFrame eq_refl).
assert(Low:forall ix,FLOOKUP(globals last)(Yag true)=Some(ValWord ix) ->
w2n ix+88<=w2n packet).
{
intros ix Name;destruct Geo as[BufKey _ _ _ _ BufEnd _].
specialize(Bound buf ix BufKey).
rewrite(f_equal(@globals 64 HostMemory.HostMemory)RetFrame:globals fin=globals last)in Bound.
specialize(Bound Name).
destruct Gr as(_&_&_&_&_&_&_&_&Tx&Fence&_);lia. }
destruct(Storage Low)as(Stored&Archive);split;[exact Stored|].
intros key Name;exact(Archive key(proj1(Order key Name))). }
intros key Name hp w q.
change(Yo(Yl fin)hp ->YbU(Yl fin)hp w q ->YiV bs key q).
rewrite RetFrame;exact(Key key(proj2(Order key Name))hp w q).
Qed.
End Qcdz.

Module QUA.
Import Q2r QXi Qv3 Q2Y Qq8 QeG QcL Qad.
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
Import Qdw Qb5 QT Qdq Qan Qev QNh QQ QpR Qai Qaf QJ Qac QqU QeW QCh Qcdv Qaa QN QG QTl QcHF QcHJ QSE Qam.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Definition history_cache_origin(b u:state 64 HostMemory.HostMemory)args:=
(reached YkH b Yjl u/\
Ygr=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args/\
exists z,evaluate(Yj2,b)=(None,z) /\clock u<=clock z/\Yl u=Yl z).

Definition YilN(b u:state 64 HostMemory.HostMemory)args:=
(u=b/\args=YkN) \/history_cache_origin b u args.

Definition YilO(origin:state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->list(exp 64) ->Prop) (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:=
let guard:=Yf3 b bo arr pl rows n bs ws in
(forall u args ls rv fin,let sys:=set_locals ls(dec_clock u)in
origin b u args ->Yyv args u sys ->reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
guard sys ->guard fin ->YPr sys fin rv bs pl rows n bo arr ws ->
YdV start sys bs arr ->YiPt start sys bs arr) /\
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->YdV start u bs arr ->YdV start v bs arr).

Definition YilP:=YilO YilN.
Import QnJ Q5x.
Definition YilQ(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:=
YilO(fun b u args=>history_cache_origin b u args/\Yiir u bs arr)
start b lower bo arr pl rows n bs ws.

Import QcC1 Qah Qbn9 Qm1 QaD0 QbO.

Import Qcdz Qcd.
Lemma YilR(start sys:state 64 HostMemory.HostMemory)bs arr:
code sys=Yi ->Yhhw start sys bs arr ->
YdV start sys bs arr ->YilL start sys bs arr.
Proof.
intros M(before&mark&packet&At&Packet&Inc&Cache)
(_&world&item&_&Work& (Name&_) &_).
assert(Workspace:forall ws,FLOOKUP(globals mark)(strlit "ws")=Some(ValWord ws) ->Ya9 start ws).
{
assert(Visit:reached body sys YoH mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
intros ws W;rewrite(proj2(Yak _ _(proj1 decoder_keeps_ws)body sys _ _ M system_keeps_cache_pointer Visit)),Name in W.
injection W as<-;exact Work. }
destruct(Cache Workspace)as((CacheAt&Gap) &dir&Layout&Header&Registry&Order).
exists before,mark,packet,dir;exact(conj At(conj Packet(conj Inc(conj CacheAt(conj Layout(conj Header(conj Registry(conj Order Gap)))))))).
Qed.

Lemma YilS(start sys:state 64 HostMemory.HostMemory)bs arr:
code sys=Yi ->Yhhw start sys bs arr ->
YdV start sys bs arr ->YiPt start sys bs arr.
Proof.
intros M Mark Cache.
destruct(YilR start sys bs arr M Mark Cache)as(before&mark&packet&dir&At&Packet&Inc&Cached&_&_&_&_&Gap).
exists before,mark,packet;exact(conj At(conj Packet(conj Inc(conj Cached Gap)))).
Qed.

 
Lemma YilT(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->w2n YG<=w2n bs ->
YdV start b bs arr ->
(forall ls rv z,let sys:=set_locals ls(dec_clock b)in
Yyv YkN b sys ->reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
Yhhw start sys bs arr/\YPr sys z rv bs pl rows n bo arr ws) ->
forall u args,history_cache_origin b u args ->lower<=clock u ->Yiir u bs arr.
Proof.
intros M B U P Site Sponge Cache First u args(_&_&z&Run&Time&Frame)Cut.
destruct beacon_call_shape as(Sb&Ab).
assert(At:reached YaV b Yj2 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run,At.
destruct(YZy b z YkN(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Site At))Run)
as(ls&rv&fin&Done& -> &Reach&Ent).
set(sys:=set_locals ls(dec_clock b))in*.
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Reach))as Root.
assert(T:lower<=clock fin)by exact(N.le_trans _ _ _ Cut Time).
destruct(First ls rv fin Ent Root Done T)as(Mark&Join).
destruct(YilM start sys fin rv lower bs pl rows n bo arr ws M B U P Root Done T Sponge Join
(YilR start sys bs arr(YP _ _(proj1 M)_ _ Root)Mark Cache))
as(_&Saved&dir&Layout&Header&Order).
split;[exact(Yih0 fin u bs arr Frame Saved)|].
assert(Key:FLOOKUP(globals fin)YbA=FLOOKUP(globals sys)YbA).
{ exact(Yap _ _(proj1 builder_key_checks)(body,sys)
(YP _ _(proj1 M)_ _ Root)ltac:(vm_compute;reflexivity)_ _ Done). }
exists dir;split;[exact(Yhcd fin u dir Frame Layout)|split].
{ intros Bound;refine(YhcO fin u sys u bs arr Frame _ _).
- rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);exact Key.
- apply Header.
intros buf tab K I;apply(Bound buf tab);
rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);[now rewrite Key|exact I]. }
intros key Name hp w q.
change(Yo(Yl u)hp ->YbU(Yl u)hp w q ->YiV bs key q).
rewrite Frame.
refine(Order key _ hp w q).
rewrite<-Key,<- (f_equal(@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);exact Name.
Qed.

Lemma YilU(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:
code start=Yi ->
(forall ls rv z,let sys:=set_locals ls(dec_clock b)in
Yyv YkN b sys ->reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
Yhhw start sys bs arr) ->
(forall u args,history_cache_origin b u args ->lower<=clock u ->Yiir u bs arr) ->
YilQ start b lower bo arr pl rows n bs ws ->
YilP start b lower bo arr pl rows n bs ws.
Proof.
intros M First Layout(Later&Tx);split;[|exact Tx].
intros u args ls rv fin sys Origin Entry Root Run Time G G' Joined.
destruct Origin as[(-> & ->)|History].
- exact(YilS start sys bs arr(YP _ _ M _ _ Root)(First ls rv fin Entry Root Run Time)).
- pose proof(evaluate_clock _ _ _ _ Run)as Ct;change(clock fin<=clock u-1)in Ct.
exact(Later u args ls rv fin(conj History(Layout u args History ltac:(lia)))Entry Root Run Time G G' Joined).
Qed.

Theorem YilV(start b u v:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws x args:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->w2n YG<=w2n bs ->
YilP start b lower bo arr pl rows n bs ws ->
YilN b u args ->
reached QG.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->
lower<=clock v ->Yf3 b bo arr pl rows n bs ws u ->
Yf3 b bo arr pl rows n bs ws v ->
YjN u bs bo ->memory u x=memory b x ->
YhsM start lower bo arr pl rows n bs ws x b u args ->
YdV start u bs arr ->YdV start v bs arr.
Proof.
intros M Base U P Sponge(Steps&_)Origin Site Run T Gu Gv Eu W Writers Cache.
destruct(YZy u v args(YP _ _(proj1 M)_ _ Site)Run)as(ls&rv&fin&Done& -> &Reach&Ent).
set(sys:=set_locals ls(dec_clock u))in*.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
pose proof(Yexe b bo arr pl rows n bs ws u sys eq_refl Gu)as Gs.
pose proof(Yexe b bo arr pl rows n bs ws(set_locals(locals u)fin)fin eq_refl Gv)as Gf.
destruct(Writers ls rv fin Ent Root Gs Eu W Done T)as(_&Join&_).
change(YdV start(Yl u)bs arr)in Cache.
pose proof(Steps u args ls rv fin Origin Ent Root Done T Gs Gf Join Cache)as Inc.
change(YdV start(Yl fin)bs arr).
exact(YiPu start sys fin rv lower bs pl rows n bo arr ws M Base U P Root Done T Sponge Join Inc).
Qed.

Theorem YilW(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws x hargs:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->w2n YG<=w2n bs ->
reached QG.entry_call start YaV b ->
YjN b bs bo ->
YhsM start lower bo arr pl rows n bs ws x b b YkN ->
Ygr=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
(forall h,reached YkH b Yjl h ->YhsM start lower bo arr pl rows n bs ws x b h hargs) ->
(forall z,evaluate(Yj2,b)=(None,z) ->lower<=clock z ->YjN z bs bo/\memory z x=memory b x) ->
YilP start b lower bo arr pl rows n bs ws ->YilG start b lower bo arr pl rows n bs ws.
Proof.
intros M Base U P Sponge R Eb Beacon Ah Hist Return Steps.
split;[|split;[|exact(proj2 Steps)]].
- intros z Run T Gb Gz.
destruct beacon_call_shape as(Sb&Ab).
assert(At:reached YaV b Yj2 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run,At.
exact(YilV start b b z lower bo arr pl rows n bs ws x YkN M Base U P Sponge Steps
(or_introl(conj eq_refl eq_refl))(Yn _ _ _ _ _ _ R At)Run T Gb Gz Eb eq_refl Beacon).
- intros h v Rh Prior Run Tv Gh Gv.
pose proof Prior as(z&Bz&Tz&Eq).
pose proof(evaluate_clock _ _ _ _ Run).
destruct(Return z Bz ltac:(lia))as(Ez&Wz).
assert(Eh:YjN h bs bo)by(change(YjN(Yl h)bs bo);rewrite Eq;exact Ez).
assert(Wh:memory h x=memory b x)by(change(memory(Yl h)x=memory b x);rewrite Eq;exact Wz).
assert(At:reached Yjl h Ygr h).
{ change(reached(Seq Ygr YhJ)h Ygr h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
rewrite Ah in At,Run.
exact(YilV start b h v lower bo arr pl rows n bs ws x hargs M Base U P Sponge Steps
(or_intror(conj Rh(conj Ah Prior)))(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ R Rh)At)
Run Tv Gh Gv Eh Wh(Hist h Rh)).
Qed.
End QUA.

Module QS4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import QcS3 QcH9 QcS4 Qgx QbV QeE Qka Qez QT Qah QU Qau QEH Qan QcEU QaT Qaj QaM Qa9 QaC Qbk QaN QQ QcB QEU Q8o QcEV Q28 QQK QcDz Qb2P QSM Qrr QEY Qai QcEb Qn1 Qaf Qc1 QJ QHL QcS7 Qaa QN Qaq QbWh QbX7 QG Qaz Qam Qct QLh.
Open Scope N_scope.

Import QRr QBP Q1M QLM QLh QdC.

Definition YIw(site:state 64 HostMemory.HostMemory):=
forall bs tx log,FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n log ->w2n log+YJ<=w2n tx ->
Yeg tx log site.

Theorem YilX input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YiMs start lower ->(exists e,YD9 start site e lower) ->
Yaw site ->YIw site.
Proof.
intros D start U P Index(e&Via&pre&mid&first&b&pl&rs&n&bo&arr&ws&cells&Path)
SiteLinks bs tx log Bs Ts J Low Before.
split;[exact SiteLinks|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YiMo input ctxt s0 k pre mid e first lower b pl rs n bo arr ws cells D U P Path
(Index pre mid e first b pl rs n bo arr ws cells Path))as Owner.
refine(Yhxp start site e lower tx log M Via Low Before _).
destruct Via as(_pre&_mid&_&_&_&_&_&Heap&Frame&Older).
destruct(Yhxg e site bs tx Frame Heap Older ltac:(lia)Bs Ts SiteLinks)as(Fields&Bound).
refine(conj Fields(conj Bound(Owner tx log _ _))).
- destruct Frame as(_&_&_&_&WarmKeys).
rewrite<-(WarmKeys(strlit "ts") (or_introl eq_refl));exact Ts.
- destruct Frame as(_&_&_&_&WarmKeys).
rewrite<-(WarmKeys(strlit "journal") (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact J.
Qed.
End QS4.

Module QXs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import QU QQn QRE QOK QcW QaI QN QmE QKw Qad.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import alignment.

Theorem YilY {F}(s:state 64 F)bs tx msg fence first fence' first' left key:
YaU s bs tx msg fence first left ->
YiF s bs tx msg fence' first' key ->
YaU s bs tx msg fence first(fun b len=>left b len \/(b=key/\len=24)).
Proof.
intros(h&os&fs&ws&H&A&Max&Bs&Tx&Fence&Msg&Top&B&T&O&R&W&Active&Unique&Bounds)
(_&right& (h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds') &Own).
pose proof(Y3Y s h _ _ Active)as Group.
unfold Yo in H';rewrite H in H';injection H' as<-.
assert(Os:os=os').
{ apply(Yvr s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Yvr s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(Yvr s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len[I|[-> ->]];[exact(Bounds b len I)|exact(Bounds' key 24 Own)]]].
split;[|exact(proj2 Active)];intros item I;split;[exact(proj1(proj1 Active item I))|].
intros b len d size[L|[-> ->]]Seg;[exact(proj2(proj1 Group item I)b len d size L Seg)|exact(proj2(proj1 Group' item I)key 24 d size Own Seg)].
Qed.
End QXs.

Module QWs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaA Qar QaC Qu1 Qag QgE QaR QN Qaz Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YilZ(base:word 64->N->Prop)(key b:word 64)n:=
base b n \/ (b=key/\n=24).
End QWs.

Module Qce0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaA Qgd QbR Qar QY QU QbG QiC QQ Qi1 QaL Qbv Qab QJ Qac QcJZ QiI Q77 QcW QaR Qbp Qct Qtc Qb31 Qauq.
Open Scope N_scope.

Theorem Yila {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell dir floor fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->Ypq s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,let more:=Yah owns packet stop in
let Inv:=fun u=>Y7 u bs tx msg fence first more/\
Yl8 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)in
reached Ybf s Ych en/\evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\table_heap_frame s en packet stop/\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\Inv en/\
(Inv mid ->Inv t/\(Yaw mid ->Yaw t) /\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YeFi s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
exists en,mid,frame,stop;intros more Inv;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Room|split;[exact Span96|split;[exact Layout|split;[exact Keys|split]]]]]]].
- exact(Y8K s en packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns M Tables Catalog Layout Span96 Keys).
- intros Ret.
destruct(Yf9 mid post bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first more Post Ret)as(Gr&Cat).
destruct(YeoT post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell dir floor msg fence first more(w2n stop-w2n packet)
(fun b len Own=>or_introl(Cover b len Own))(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Cat Result)as(G&C&Words).
split;[exact(Yf9 last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj G C))|].
split.
{ intros Links;apply(Yce last t Final).
exact(Yhxt post last packet(ValWord packet)bs tx msg fence first more(w2n stop-w2n packet)
(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Result
(Yce mid post Post Links)). }
intros a End;change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(Words a End);exact(f_equal(fun x=>memory x a)Post).
Qed.
End Qce0.

Module Q4X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QaA Qgd QbR Qar QY QU QbG QiC QQ Qi1 QaL Qbv Qab QJ QaV Qac QcJZ Qce0 QiI Qh4 QcW Qa7 Qaa QaR QG Qad Qbp Qct Qtc Qb39 QcT7 QxJ.
Open Scope N_scope.

Section Wrapper.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition Yilb(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall en mid frame packet stop,
let owns:=Yah regions packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Ych en msg packet ->reached QG.entry_call start Ych en ->
evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->registered mid ->Yaw en ->Yaw mid.

Definition Yilc(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall route last packet stop,
let owns:=Yah regions packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower YdI route msg packet ->reached QG.entry_call start YdI route ->
evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->
Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
Yj entry msg 24=Word(n2w 0) ->(forall key,List.In key Yrn ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached Ybf entry YdI route ->registered route ->
registered last/\(Yaw route ->Yaw last) /\forall a,watch a ->memory last a=memory route a.

Theorem Yild(site:state 64 F)ls ret msg ptr packet tx log buf dir floor fence first(owns:word 64->N->Prop)(watch:word 64->Prop):
let s:=set_locals ls(dec_clock site)in
mapped start ->reached QG.entry_call start YcS site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->
Ya s(strlit "msg")msg ->Ypq s msg ->Yj s msg 24=Word ptr ->
(ptr=n2w 0 \/sourceBase<=w2n ptr) ->Yo s packet ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(sourceBase<=w2n ptr ->Yep9 start lower bo arr pl rows n bs ws s msg tx log buf dir floor fence first owns watch) ->
(sourceBase<=w2n ptr ->Yilb s msg tx log buf dir floor fence first owns watch) ->
Yilc s msg tx log buf dir floor fence first owns watch ->
Yaw s ->Yaw ret/\
exists stop,Y7 ret bs tx msg fence first(Yah owns packet stop) /\
Yl8 ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) /\
forall a,watch a ->w2n a+8<=w2n packet ->memory ret a=memory s a.
Proof.
intros s M At Enter Run Cut Named Region Cell Low Hp Cover Tables Cat Before Process PL Create Links.
assert(Visit:reached QG.entry_call start Ybf s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(Origin:forall p en,reached Ybf s p en ->wrapper_packet_origin start lower p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct Low as[->|Low].
- destruct(YiNr s ret msg(n2w 0)packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)
as(route&last&stop&To&End&Frame&Msg&Target&Out&Room&Span&Layout&Keys&GKeep&Init).
pose proof(YaO _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
destruct(Create route last packet stop(Origin _ _ To) (Yn _ _ _ _ _ _ Visit To)
End ltac:(lia)Msg Target Out Room Span Before Layout Keys Cell GKeep To Init)as(Last&Carry&Keep).
destruct(Yf9 last ret bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Frame Last)as(Gr&Scan).
split.
{ apply(Yce last ret Frame).
apply Carry;exact(Yhxs s route bs tx msg fence first packet stop owns Tables Layout Links). }
exists stop;split;[exact Gr|split;[exact Scan|]].
intros a E Below;change(memory(Yl ret)a=memory s a);rewrite Frame;change(memory last a=memory s a).
rewrite(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
- destruct(Yila s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns
Cover Ms Named Region Cell Low Tables Cat Run)
as(en&mid&frame&stop&To&Body&Msg&Room&Span&Layout&Keys&Init&Finish).
pose proof(YaO _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct(Process Low en mid frame packet stop
(Origin _ _ To) (Yn _ _ _ _ _ _ Visit To)Body ltac:(lia)Msg Room Span Layout Keys Init)as(End&Keep).
destruct(Finish End)as((Returned&Scan) &Carry&Tail).
split.
{ apply Carry;exact(PL Low en mid frame packet stop(Origin _ _ To) (Yn _ _ _ _ _ _ Visit To)
Body ltac:(lia)Msg Room Span Layout Keys Init End
(Yhxs s en bs tx msg fence first packet stop owns Tables Layout Links)). }
exists stop;split;[exact Returned|split;[exact Scan|]];intros a E Below.
rewrite(Tail a Below),(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
Qed.

End Wrapper.
End Q4X.

Module QWJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaA Qar QY QU QdC QbG Qjd QRk Qaj QQ QdN QMD Qmb QSz Qbv Qxr QPQ QSl QQs Qab Qai QJ QQn QGP QXs QRE QIq QgE Qh4 QcW Qa7 QN QG Qaz Qad QiK QE5 QsI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QWs QiD Qah Qa9 Qgx QeE QFP QaR.

Import alignment.
Definition Yile {F}(start:state 64 F) (lower:N)(bo arr pl rows n bs ws:word 64)
(sc:state 64 F) (sc_ls:fmap mlstring(panSem.v 64)) (result:state 64 F) (value:panSem.v 64)
(obligation:state 64 F->word 64->word 64->word 64->word 64->word 64->word 64->N->word 64->word 64->(word 64->N->Prop)->(word 64->Prop)->Prop):=
let site:=sc in let ls:=sc_ls in let ret:=result in let val:=value in
forall key msg ptr tx log buf dir floor fence first,
let entry:=set_locals ls(dec_clock site)in
let owns:=YilZ(YMY(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(YE bs)arr)key in
Ya site(strlit "sender")key ->Yj site msg 16=Word key ->aligned 3 key ->
reached QG.entry_call start YcS site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->
evaluate(Ybf,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->
Yep8 bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->
Ybt site log/\YbM bs tx log bo arr floor ->
YaU entry bs tx msg fence first owns ->Y85 site bs tx fence ->storage_before site tx fence ->Yhoq site bs bo ->
YfpH site bs pl rows n bo arr tx log buf ws dir floor fence ->
YLW site msg fence first ->QMD.YNy site bs tx msg fence first ->(Yj site msg 24=Word(n2w 0) ->YgX site msg fence) ->
((ptr<>n2w 0 ->Yj site msg 32=Word ptr) /\(ptr=n2w 0 ->YelH site msg msg)) ->
(ptr=n2w 0 \/sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs) ->
obligation entry ptr msg tx log buf dir floor fence first owns(Yhrn site).

Import Q4X Qct Qgd.
End QWJ.

Module Qce1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaA Qar QY QU QdC QbG Qjd QRk Qaj QQ QdN QMD Qmb QSz Qbv Qxr QPQ QSl QQs Qab Qai QJ QQn QGP QXs QRE QIq QgE Qh4 QcW Qa7 QN QG Qaz Qad QiK QE5 QsI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QWs QiD Qah Qa9 Qgx QeE QFP QaR.

Import alignment.

Import HostMemory.
Import QWJ QeW Qzk QBP Qn7 QSY Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yilf(start:S)lower bo arr pl rows n bs ws site ls ret val:=
Yile start lower bo arr pl rows n bs ws site ls ret val
(fun entry ptr msg tx log buf dir floor fence first owns watch=>
Ym6 site bs pl rows n bo arr tx log buf msg fence first ->
YdV start entry bs arr ->YdV start ret bs arr).
End Qce1.

Module Qce2.
Import Qaa.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbg Qag Qbw QdP Qao Qbq Qbu QbX Qab Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qi2 Qbv Qam Qgx Qak Qgs Qah QdN Qdu QcS Qa6 QLm QZ0 QAv Qc2D QFj Qco QfW Q64 Qdn QbC QOf QiB QQd Qdi QaY Qbx QbV Qbk QcG QbX3 QeJ Qn4 Qfd QaV Qc2E Qb2K Qtf Qbo QaB Qe6 Qbr Qc23 QbO QaD0 Qac Qay.
Theorem Yilg {F}(start w t:state 64 F)lower bo cell rv:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->w2n cell+8<=w2n bo+88 ->
reached QG.entry_call start Yhe w ->FLOOKUP(globals w)(strlit "bo")=Some(ValWord bo) ->
evaluate(Yhe,w)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(forall en z out,(forall msg,Ya w(strlit "m")msg ->Ya en(strlit "msg")msg) ->Yl en=Yl w ->reached Yhe w Ybf en ->reached QG.entry_call start Ybf en ->evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
memory z cell=memory en cell) ->
(forall en z out u v,reached Yhe w Yfc u ->reached QG.entry_call start Ybf en ->evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),z) ->
reached QG.entry_call start Yfc u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
Ya u(strlit "out")out ->w2n cell+8<=w2n out ->evaluate(Ybo,u)=(None,v) ->lower<=clock v ->
memory v cell=memory u cell) ->
memory t cell=memory w cell.
Proof.
intros M B U P Small Root Name Run Time Wrapper Merge.
pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(Self:reached Yhe w YbfG w)by(apply reached_root).
change(evaluate(YbfG,w)=(Some(panSem.Return rv),t))in Run.
assert(Binding:YbfG=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]YbfF)by reflexivity;rewrite Binding in Self,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Self Run)as(vs&body&ls&rt&val&z&last&Args&Look&En&Call&Post&Tail&Frame&Clock).
destruct route_callers as(_&_&_&_&Fn&_).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock w))in*.
destruct(YAJ en z val C Call)as(out& -> &Heap&_).
set(u:=set_var(strlit "out")(ValWord out)(set_locals(locals w)z))in*.
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(pre&Skip&Suffix).
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Local:reached Yhe w Yfc u)by(eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Here:reached QG.entry_call start Yfc u)by(exact(Yn _ _ _ _ _ _ Root Local)).
rewrite system_incorporate_shape in Suffix.
destruct(YaD Ybo _ _ _ _ eq_refl Suffix)as(v&Inc&Mark).
assert(AtMark:reached QG.entry_call start YoH v)by(rewrite system_incorporate_shape in Here;eapply reached_child;[exact Here|eapply seq_right_run;exact Inc]).
pose proof(evaluate_clock _ _ _ _ Mark)as Cm;pose proof(evaluate_clock _ _ _ _ Inc)as Ci.
assert(Tz:lower<=clock z)by(change(clock v<=clock z)in Ci;lia).
destruct(YdK8 start en lower M B U P(Yn _ _ _ _ _ _ Root En)ltac:(pose proof(evaluate_clock _ _ _ _ Call);lia))as(b&h&Bo&Hp&Room).
change(FLOOKUP(globals w)(strlit "bo")=Some(ValWord b))in Bo;rewrite Name in Bo;injection Bo as<-.
rewrite Heap in Hp;injection Hp as<-.
assert(O:Ya u(strlit "out")out)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ov:Ya v(strlit "out")out).
{ destruct(YbC _ _ _ _ _ Inc Logic.I)as(x&q&l&sh&value&end_&_&_&_&_& ->);exact O. }
assert(Older:w2n cell+8<=w2n out).
{ lia. }
pose proof(YhRM start v last lower out _ rv M B U P AtMark Ov Older ltac:(lia)Mark)as Clean.
change(memory t cell=memory w cell).
rewrite(f_equal(fun s=>memory s cell)Frame:memory t cell=memory last cell),Clean.
rewrite(Merge en z out u v Local(Yn _ _ _ _ _ _ Root En)Call Here eq_refl eq_refl eq_refl O Older Inc ltac:(lia)).
assert(Arg:forall msg,Ya w(strlit "m")msg ->Ya en(strlit "msg")msg).
{ intros msg LocalMsg;cbn[extra.OPT_MMAP eval]in Args;rewrite LocalMsg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _;reflexivity|discriminate Look]. }
exact(Wrapper en z out Arg eq_refl En(Yn _ _ _ _ _ _ Root En)Call Tz Name).
Qed.
End Qce2.

Module Qce3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm QaT QeL QbE QaB Qxt QwX QpM QqF Qq2 Qfs Qbk Qnd.
Local Opaque functions keeps_key Qah.entry_ok YDY forallb.
Import QF0 Qahk Qdw Qdq Qac QwX.
Theorem Yilh input ctxt s0 k sys ptr key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->List.In key YtX ->FLOOKUP(globals sys)key=Some(ValWord ptr) ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Member Target;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcwH input ctxt s0 k st key D Visit Member)as(bs&p&B&P&Fit).
pose proof(YP _ _ C _ _ Visit)as Cs;destruct(YcvX key Member)as(Stable&_&Kept&_).
rewrite(proj2(Yak _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as<-.
exists bs;split;[rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
Definition Yili key:=
keeps_key key YDY(Yh guestFn_process_unchecked_system_transaction) &&
keeps_key key YDY YoU&&keeps_key key YDY YhJ.
Example previous_system_target_checks:forallb Yili YtX=true.
Proof. vm_compute;reflexivity. Qed.
End Qce3.

Module Qce4.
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
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB QrW QMt QLu Qby QaRX Q9F QaYA QHj Q1w.

Import QjY QcE Qan.
Theorem Yilj {F}(start sys mid mark after second done_:state 64 F)target cell lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdX 8 "addr",mark)=(None,after) ->
Yl second=Yl after ->Ya second(strlit "addr")target ->evaluate(YdX 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yo second hp ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->
112<=w2n owner ->88<=w2n cell ->w2n cell+8<=w2n owner ->memory done_ cell=memory sys cell.
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time Floor Above Below.
assert(At:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YtI start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(Ycvw start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
pose proof(Ycw0 start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
destruct(ProofBatch0049.Qu0.YcaM start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yo(Yl second)hp)in H;rewrite Frame in H;change(Yo after hp)in H;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
assert(F2:older_words second done_ base).
{ apply(Ycvr second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yo(Yl second)hp);rewrite Frame;exact H|change(Yan(Yl second)base 8 src);rewrite Frame;exact Slot|change(YHe(Yl second)frontier src 20 24);rewrite Frame;exact Live]. }
destruct FreshKeep as(_&_&_&K0);destruct F1 as(_&_&_&K1).
rewrite(F2 cell Above Below);change(memory(Yl second)cell=memory sys cell);rewrite Frame;change(memory after cell=memory sys cell).
rewrite(K1 cell Above Below);change(memory(Yl mark)cell=memory sys cell);rewrite E;exact(K0 cell Above Below).
Qed.
End Qce4.

Module Qce5.
Import Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS QaiA Qce4.
Theorem Yilk input ctxt s0 k sys fin lower bs pl rows n bo arr ret cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFt sys bs pl rows n bo arr ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists st last rv target tx log builder,Ya sys(strlit "target")target/\memory st cell=memory sys cell/\reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\
Ya st(strlit "addr")target/\w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\YaZ st bs pl rows n bo arr tx log builder/\exists result,Yl result=Yl last/\Yd7X sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init CellLo CellOld;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yd7Y input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)
as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.Qu0.YcaM start sys mid mark after target M(Yae _ _ _ D)At Fresh Frame Addr Mark)
as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))
as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Yc1 mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycvs _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)
as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(Gs:YaZ second bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd7V second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Yc1 second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaO _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h&old&fresh&Hp&Al&FitHeap&TxGap&_&_&Tx&_).
assert(KeepWord:memory st cell=memory sys cell)by(exact(Yilj start sys mid mark after second st target cell lower tx h M(Yae _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)ltac:(lia)ltac:(lia)ltac:(lia))).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High(conj Post(ex_intro _ result(conj Final Cont)))))))))).
Qed.
End Qce5.

Module Qce6.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL Qahk Qh8 Qq2 Qa7 QpH QqF.
Theorem Yill input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaZ st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->
Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
List.In key YtX ->FLOOKUP(globals sys)key=Some(ValWord cell) ->w2n cell+8<=w2n bs ->memory last cell=memory st cell.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Member Bound CellOld.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yph _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(memory(Yl last)cell=memory st cell);now rewrite Eq.
- assert(MarkG:YaZ en bs pl rows n bo arr tx log builder)by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd5B en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:YaZ before bs pl rows n bo arr tx log builder)by(change(YaZ(Yl before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaO _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(YdaZ start sys key M(Yae _ _ _ D)Sys Member)as(p&post&nib&_&Nib&Nlo&Sp&_&Post&Look&_);rewrite Bound in Look;injection Look as<-.
assert(88<=w2n cell)by(assert(88<=w2n YG)by(vm_compute;discriminate);lia).
pose proof(YP _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(Yll _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yak _ _(proj1 nibble_key_checked) (Yh guestFn_process_unchecked_system_transaction)sys after_block_read before Cs ltac:(vm_compute;reflexivity)AtW)),
(proj2(Yak _ _(proj1 nibble_key_checked)YCJ post _ _ Cp ltac:(vm_compute;reflexivity)Post));exact Nib. }
destruct Gw as(hp&old&fresh&Hp&_&Hi&BsFit&TxFit&_).
pose proof(Yn _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ cell=memory before cell).
{ apply(YjQ before done_ cell rv(YP _ _(proj1 M)_ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib cell lower rv D Root Hp Hi ltac:(lia)N Nlo Sp U P Read ltac:(lia)). }
change(memory(Yl last)cell=memory st cell);rewrite Exit;change(memory done_ cell=memory st cell);rewrite W.
change(memory(Yl before)cell=memory st cell);rewrite Next;change(memory fin cell=memory st cell).
rewrite(Kept(n2w 88)(w2n bs+80-88)cell);[change(memory(Yl en)cell=memory st cell);now rewrite Entry|left;unfold Ybq;right;right;right;right;right;auto|unfold YB;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
End Qce6.

Module Qce7.
Import Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 QaiB QaiC QES Qca Qce5 Qce6 QqF.
Theorem Yilm input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFt sys bs pl rows n bo arr ->
w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->
List.In key YtX ->FLOOKUP(globals sys)key=Some(ValWord cell) ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists lookup codefin cv target tx log builder,Ya sys(strlit "target")target/\memory codefin cell=memory sys cell/\reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\
evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\
w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\YaZ lookup bs pl rows n bo arr tx log builder/\Yd7W sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor BlockOrder Member Bind Small CellOld.
destruct(Yilk input ctxt s0 k sys fin lower bs pl rows n bo arr ret cell D At U P Cut Run Base Bs Init Small CellOld)
as(st&last&rv&target&tx&log&builder&Target&Word&Site&Read&Enough&Addr&KeyEnd&Low&High&G&result&Final&lookup&codefin&cv&CodeAt&Code&Key&Done&Memory).
assert(End:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yd7d input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End)as After.
assert(Gr:YaZ result bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp&old&fresh&Ptr&Al&Hi&Fit&TFit&B&_).
destruct(Memory hp Ptr Hi)as(next&Hn&Span&Ts&Dom&Byte&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(YXY start lookup next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
assert(Gl:YaZ lookup bs pl rows n bo arr tx log builder).
{ apply(Yd4p result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(Ymz input ctxt s0 k sys _ lookup D At CodeAt)as(owner&Bval&Buf).
rewrite Bn,B in Bval;injection Bval as<-.
assert(Back:memory codefin cell=memory sys cell).
{ rewrite(YdbC lookup codefin bs pl rows n bo arr tx log builder cv cell(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At CodeAt))Gl Buf BlockOrder KeyEnd Code ltac:(lia)ltac:(lia)),(Keep cell ltac:(lia));change(memory(Yl result)cell=memory sys cell);rewrite Final;change(memory last cell=memory sys cell).
rewrite(Yill input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv key cell D At Site U P G Floor Addr Low ltac:(lia)Read End Member Bind CellOld);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
exact(conj Gl Done).
Qed.
End Qce7.

Module Qce8.
Import QaA QCb Qbp Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QpH QpM QF0 Qbo Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qv2 QQd QKQ QOf QPd QAI Qca Qdn Qdi Qa8 QaiD QahE QaiE Qdw QiB Qce7 QqF.
Theorem Yiln input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFt sys bs pl rows n bo arr ->
w2n YG<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->
List.In key YtX ->FLOOKUP(globals sys)key=Some(ValWord cell) ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log builder target,Ya sys(strlit "target")target/\memory wrapper cell=memory sys cell/\Yj wrapper msg 24=Word target/\reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe wrapper/\
evaluate(Yhe,wrapper)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\clock fin=clock last/\
Ya wrapper(strlit "m")msg/\(Yaj bs tx/\w2n YG<=w2n bs) /\YaZ wrapper bs pl rows n bo arr tx log builder/\exists fence first,YcV wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo Member Bind CellLo CellOld.
destruct(Yilm input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell D At U P Cut Run Base Bs Init Floor Lo Member Bind CellLo CellOld)
as(lookup&codefin&cv&target&tx&log&builder&Target&Word&CodeAt&Code&Key&End&Low&High&Group&ready&extlast&Ready&Frame&Ext&Exit&Time).
destruct(Ymz input ctxt s0 k sys _ lookup D At CodeAt)as(owner&B&Buf).
pose proof Group as(h&old&fresh&_&_&_&_&_&BG&_);rewrite BG in B;injection B as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Yd7n lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
assert(Gr:YaZ ready bs pl rows n bo arr tx log builder)by(change(YaZ(Yl ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(Yd7g YF9 Yla Yhe ready extlast ret returning_system_constructor_path Ext)
as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdO _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&_).
destruct(Y0T sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7k start wrapper next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaO _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YczO input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)
as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YHs _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YHs _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite<-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

destruct(YdZP _ _ _ _(Yh guestFn_process_unchecked_system_transaction)start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(par&Self&Path).
pose proof(YcvH sys par(proj1 Ms)Self)as<-.
assert(Twarg:Ya wrapper(strlit "target")target)by(unfold Ya;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Target).
pose proof(YdbE start wrapper msg target lower M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name Twarg)as To.
pose proof Gr as(h0&o0&f0&Ptr0&_&_&BsFit&TxFit&_);unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep cell ltac:(lia));change(memory(Yl ready)cell=memory sys cell);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y49 ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(YczT ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Qce8.

Module Qce9.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qac Qaz Qas Qca QeR Qes Qf3 QaC QFL.

Import Qbs Qfe Qcr Qfx QaI Qbb Qey Qd2 Qar Qdw Qdq Qev Qde Qcn Qai QUT Qoh Qaq Qa5 QaO.

Import alignment.
Import QIk Qbj Qcl QjY QdS Qc1 QaW QFL QbA.



Import Qc2B Qcw Qc2A QaY6 QiL Qv2.

Import Qgg Qf7 QaYI Qc2C Qgx Q2h.



Import QOf QiB QQd Qdn Qn4.

Import Qjw QbO QaD0 Qbv QE8 Qlr Qdb QqU QeJ QaB Qaw Qbo Qay QxN.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Definition Yilo:=match body with Seq _(DecCall _ _ _ _ tail)=>tail|_=>panLang.Skip end.
Local Lemma Yilp {F}(en z:state 64 F)rv:
evaluate(body,en)=(Some(panSem.Return rv),z) ->clock z+2<=clock en.
Proof.
intros Run.
change(evaluate(Seq Yexk(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yilo),en)=(Some(panSem.Return rv),z))in Run.
destruct(YaD Yexk _ en z rv eq_refl Run)as(mid&Fresh&Rest).
pose proof(YkC _ _ _ _ Fresh)as Nz.
destruct(YbC _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&sh&v&last&_&_&Call&_&Eq).
pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock last<=clock en-1)in T.
assert(Tm:clock mid=clock last)by(rewrite Eq;reflexivity).
pose proof(Yao4 _ _ _ _ _ _ _ _ Rest)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(args&p&locals0&shape&val&result&finish&_&_&Code&End& ->).
pose proof(evaluate_clock _ _ _ _ Code)as Tc;change(clock result<=clock mid-1)in Tc.
pose proof(evaluate_clock _ _ _ _ End)as Te;change(clock finish<=clock result)in Te.
change(clock finish+2<=clock en);lia.
Qed.
End Qce9.

Module QceA.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qdw Qb5.
Local Definition Yilq(p:prog 64):=match p with
|panLang.Call _ f(Var Global k::_)=>bool_decide(f=strlit "process_unchecked_system_transaction") &&bool_decide(k=strlit "beacon_roots_address")
|_=>false end.
Local Example beacon_invocation_parent:unique_route[seq_first]Yilq YaV Yj2.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yilr {F}(start b:state 64 F):
code start=Yi ->reached QG.entry_call start Yj2 b ->reached QG.entry_call start YaV b.
Proof.
intros C At;destruct(YeF _ _ _ _ _ _ beacon_invocation_parent C At)as(s&P&q&u& [= <-] &E&_& <-).
rewrite(proj1 beacon_call_shape)in E.
destruct(seq_child_cases _ _ _ _ _ E)as[(_& ->)|(Bad&_)];[exact P|discriminate Bad].
Qed.
End QceA.

Module QceB.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC Qbs Qb0U Qabq Qb0V Qce9 Qlr.
Theorem Yils input ctxt s0 k b en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->
reached YaV b(Yh guestFn_process_unchecked_system_transaction)en ->
clock en=clock b-1 ->lower<=clock en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists bo,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\Yeev en bo.
Proof.
intros D start Visit At Tick Cut Prior Saved.
destruct(Yeew input ctxt s0 k en lower D(Yn _ _ _ _ _ _ Visit At)Cut Prior Saved)
as(b' &first&bo&B&F&Bo&Tables& [Same|Later]).
- subst first;exists bo;auto.
- assert(b'=b)by(exact(YfG start b' b(evaluate_decls_functions _ guestAst s0 D)B Visit));subst b'.
destruct Later as(v&mid&tail&Call&Frame&Ct&R&Path).
pose proof(Qce9.Yilp first mid v Call).
pose proof(YaE _ _ _ _ F);pose proof(YaE _ _ _ _ Path);lia.
Qed.
Import QceA.
End QceB.

Module QceC.
Import Qava Qlr QaA QCb Qbp Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QF0 Qbo Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qv2 QQd QKQ QOf QPd QAI Qca Qdn Qdi Qa8 QZ Qf3 Qcr QaI Qgr Qjw QbO Qco Qva QbI Qce2 Qce3 QqF Qahk Qb0U Qce8.

Import QdT.

Import QpM QwX QceB QUA Qdw Qb5 QT Qdq Qan Qev QNh QQ QpR Qai Qaf QJ Qac QqU QeW QCh Qcdv Qaa QN QG QTl QcHF QcHJ QSE Qam.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


Import Qdi Qdn QeB QHH QHA QGF QAW QG3 QGC QGG Qpx QmI Qi1 QdN Qao Qc2t.
 
Definition Yilt(start b:state 64 HostMemory.HostMemory)lower:=
forall ls rv fin,let sys:=set_locals ls(dec_clock b)in
Yyv YkN b sys ->reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
forall bo key cell,FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
Yeev sys bo ->List.In key YtX ->
FLOOKUP(globals sys)key=Some(ValWord cell) ->
(forall pl,Ya b(strlit "pl")pl ->w2n cell+16<=w2n pl) ->
YPy start sys lower cell/\
(forall u v,reached body sys Yfc u ->
evaluate(Ybo,u)=(None,v) ->memory v cell=memory u cell).
End QceC.

Module QceD.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qahk Qh8 Qq2 Qa7 QcB Qf7 Qgg Qad Qae QiL Qcw Qah ProtectedGlobal QU Qai Qaj Qau Qac Qaa QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Import Qava Qlr Qb5 QeQ Qan QqF Qce3.

 
Theorem Yilu input ctxt s0 k sys key cell p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->
List.In key YtX ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
reached body sys p s ->exists nib,FLOOKUP(globals s)YaH=Some(ValWord nib) /\
w2n nib+64<=w2n cell/\w2n YG<=w2n cell.
Proof.
intros D start Root K Bind At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YdaZ start sys key M(Yae _ _ _ D)Root K)
as(x&post&nib&_&Nib&Nlo&Sp&_&Post&Lookup&_).
rewrite Bind in Lookup;injection Lookup as<-.
pose proof(YP _ _(proj1 M)_ _ Root)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(Yll _ _ _ _ Post);exact Cs).
exists nib;split;[|tauto].
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)body sys p s Cs ltac:(vm_compute;reflexivity)At)),
(proj2(Yak _ _(proj1 nibble_key_checked)YCJ post _ _ Cp ltac:(vm_compute;reflexivity)Post)).
exact Nib.
Qed.

Theorem Yilv input ctxt s0 k sys key cell lower en last hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->
List.In key YtX ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached body sys after_block_read en ->Yo en hp ->w2n hp<=w2n Yz ->w2n cell+8<=w2n hp ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
memory last cell=memory en cell.
Proof.
intros D start Root K Bind U P At Hp Top Room Run Time.
destruct(Yilu input ctxt s0 k sys key cell _ en D Root K Bind At)
as(nib&Nib&Lo&Sp).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Site)as C.
apply(YjQ en last cell rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib cell lower rv D Site Hp Top Room Nib Lo Sp U P Run Time).
Qed.
End QceD.

Module QceE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qn1 QnS QBS Qcc Qez Qb1 Qar Qahk QF0 QiB Qc1 Qv2 Qfd Qaux Qauy Qa1 Qan QbV QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau Qrr Qa8 Qa9 Qcw QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YxU:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yla).

Import Qavb QfP Qavd QG9 Qcr QeQ Qaq Qcl Qaz Qby Qad QZ Qb5 Qgg Qf7 QcB QaM QceD QqF Qbs.
Theorem Yilw input ctxt s0 k b out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yas out ->reached Yas out body sys ->
reached body sys ext_body en ->Ya sys(strlit "target")target ->Ya en(strlit "addr")target ->
YbP sys bo arr pl rows n bs cell ->
YaZ en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->
sourceBase<=w2n target ->w2n target+20<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall name,List.In name YtX ->FLOOKUP(globals sys)name=Some(ValWord cell) ->memory last cell=memory en cell.
Proof.
intros D start Beacon Local Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut name Member Bind.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(Yn _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(YaE _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yilu input ctxt s0 k sys name cell ext_body en D Root Member Bind Visit)
as(nib0&N0&Nlow&Sponge).
destruct Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&
hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo0 input ctxt s0 k out body sys D Out Site)as(owner' &B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(Yva input ctxt s0 k out body sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len).
{ right;right;right;right;right;split;reflexivity. }
assert(W:YB base len cell).
{ unfold YB,len,base;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n YG)by(vm_compute;discriminate);lia. }
assert(Apart:w2n cell+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n cell)by(left;lia).
refine(proj2(YeHM bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv(fun st=>memory st cell=memory en cell)D Out Ext(conj Tables Cat)
Floor ltac:(lia)Low Near Addr U P(fun x y Keep Seen=>eq_trans(Keep base len cell R W Apart)Seen)eq_refl _ Run Cut)).
intros v z ret AtV(Group&_)TimeZ Witness Seen.
destruct Group as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len(or_introl R))as(_&_&Top).
pose proof(Yn _ _ _ _ _ _ Visit AtV)as AtW.
refine(eq_trans _ Seen).
exact(Yilv input ctxt s0 k sys name cell lower v z h ret
D Root Member Bind U P AtW Hp High ltac:(unfold YB in W;lia)Witness TimeZ).
Qed.
End QceE.
