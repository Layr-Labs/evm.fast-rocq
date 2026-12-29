From Candidate Require Import ProofBatch0054 ProofBatch0080 ProofBatch0000 ProofBatch0073 ProofBatch0034 ProofBatch0001 ProofBatch0076 ProofBatch0045 ProofBatch0024 ProofBatch0039 ProofBatch0012 ProofBatch0007 ProofBatch0032 ProofBatch0052 ProofBatch0013 ProofBatch0062 ProofBatch0057 ProofBatch0040 ProofBatch0085 ProofBatch0093 ProofBatch0089 ProofBatch0021 ProofBatch0019 ProofBatch0028 ProofBatch0011 ProofBatch0046 ProofBatch0067 ProofBatch0006 ProofBatch0023 ProofBatch0002 ProofBatch0063 ProofBatch0078 ProofBatch0047 ProofBatch0072 ProofBatch0003 ProofBatch0044 ProofBatch0056 ProofBatch0075 ProofBatch0004 ProofBatch0026 ProofBatch0086 ProofBatch0071 ProofBatch0074 ProofBatch0051 ProofBatch0068 ProofBatch0055 ProofBatch0035 ProofBatch0061 ProofBatch0065 ProofBatch0025 ProofBatch0059 ProofBatch0090 ProofBatch0005 ProofBatch0058 ProofBatch0043 ProofBatch0060 ProofBatch0010 ProofBatch0022 ProofBatch0084 ProofBatch0036 ProofBatch0083 ProofBatch0038 ProofBatch0070 ProofBatch0079 ProofBatch0069 ProofBatch0041 ProofBatch0018 ProofBatch0014 ProofBatch0082 ProofBatch0091 ProofBatch0077 ProofBatch0081 ProofBatch0092 ProofBatch0088 ProofBatch0064 ProofBatch0066 ProofBatch0053 ProofBatch0037.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.

Module QbTd.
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
Import QaA Qb8i QT QU Qb8n QAZ QsF Qan Qaj QOd QQ QbT QsN QnT QVn Qab Qai Qaf QJ QaS Qcq Qaa QMI QaI QaR QMy QN Qaq QG Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Lemma YgJZ {F}(s t:state 64 F)low ret:
code s=Yi ->YaJ low(globals s) ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
YaJ low(globals t).
Proof.
intros C Init Run;refine(Yho _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.

Theorem YgJa input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yue s bs pl rows n bo arr tx log builder msg fence first L ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\
Yue t bs pl rows n bo arr tx log builder msg fence first L/\
frozen(YF5(YS bs pl rows n bo arr tx log builder fence first)L)bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(Yf43 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YF5(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YGj(Yh guestFn_get_account_optional)s
(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y1U en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf5w en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)
as(Post&Own&Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&_&Lim&_).
destruct(YgJZ s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(stop&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf44 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf4O s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold YB in Cell;lia.
Qed.
End QbTd.

Module QbTe.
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
Import QbTc QbTd QbMa Qb8m QT Qa3 QU Qb8n QrX Qan QrP Qaj QaC QOd QkU QQ QbT QsN QnT Qab Qai Qg7 Qaf QJ Qaa QaI QMy QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YgJb input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YfxS bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YgJY bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms _
s t key ret(reached_root _ _)RM Kp Kb Ka Run).
intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YfxW bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YU7 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.

Lemma YgJc {F}(s t:state 64 F)r:
panSem.code s=Yi ->evaluate(Yh guestFn_get_account_optional,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbG _ _(@YmP F key) (Yh guestFn_get_account_optional)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.

Theorem YgJd input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Yo s hp ->Yf4L s t tx hp ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
destruct(YgJa input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L
D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop&old' &fresh' &warm' &New) &Et&Keep).
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc0 s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_&_&Lim&BT&_&_&_&_&Bs&Ts&_).
pose proof New as(Pt&_&_&_&_&_&_&_&Bs' &Ts' &_).
destruct(YgJZ s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next&Ptr&Grow&_).
pose proof(Yc0 t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf4M s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(YgJc s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold YB in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold YB in Cell;lia|].
exists log,YJ;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf4O s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold YB in Cell;lia.
Qed.
Theorem YgJe input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(YgJb input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_&_&_&_&Keep).
destruct RM as(hp&_&_&_&H&_).
exact(YgJd input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp
D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H(Keep hp H)).
Qed.
End QbTe.

Module QbTf.
Import Qb83.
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
Import Q6O Qb8l QbMb QvS Qcw QAy QbR QeG Qar QY Qah Qan QZ Qme Qd5 QQ Qvw QmF QcB Qab Qai QJ QMy QN QDR QG QEJ Qad Qee Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Example witness_builder_keys:
keeps_key(Yag true)Yhh after_block_read=true/\
keeps_key(Yag false)Yhh after_block_read=true/\
keeps_key(strlit "bal_accounts")Yhh after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YgJf {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,(w2n pl<=w2n a \/Yf27 head bs pl bo a) ->w2n a+8<=w2n hp ->memory t a=memory s a) ->G t.
Proof.
intros G M Before PL B L O BA Low Ptr Pt Al Span BG TG Ac Names Dom By Preserve.
assert(Keep:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a Start;exact(Preserve a(or_introl Start))).
pose proof Before as(Pair& (Warm&Fields) &Early).
destruct(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)
as(h&old&fresh&warm&Lay).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
split.
- refine(Yf4J s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
M Pair Lay Pt Al Span BG TG Ac Names Dom By Low ltac:(lia)L _ _).
+intros;apply Keep;lia.
+intros a Cell;apply Keep.
*pose proof(YHS s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Lay a Cell);lia.
*exact(Ys0 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Lay a Cell).
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(Yrj s t msg ltac:(lia));[intros a[Start Limit];apply Keep;lia|exact Warm].
*apply(YhD s t tx Fields);intros spec I;pose proof(YCe spec I).
unfold Yj;apply Keep;rewrite Yq by lia;lia.
+intros a E;rewrite<-(Early a E);apply Preserve;[right;exact E|].
exact(Yf29 head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair)Ptr a E).
Qed.

Theorem YgJg input ctxt s0 k lower head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->reached QG.entry_call start after_block_read s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl ->FLOOKUP(globals head)YaH=Some(ValWord nib) ->
evaluate(after_block_read,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G M Site U P State PL B L O BA Low Sponge Nib Bound HeadNib Run Time.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 State))as(hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&_).
destruct(Yxd input ctxt s0 k s t lower pl hp nib ret D Site U P Time H A ltac:(lia)Sponge Nib Bound Run)
as(top&Pt&Al&Span&BG&TG&Dom&By&Keep).
destruct witness_builder_keys as(KT&KF&KA).
refine(YgJf head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top
Ms State PL B L O BA Low H Pt Al Span BG TG _ _ Dom By _).
- exact(Yap _ _(proj1 accounts_key_preserved)(after_block_read,s)(proj1 Ms)KA _ _ Run).
- intros[].
+exact(Yap _ _(proj1 system_keeps_builder_globals)(after_block_read,s)(proj1 Ms)KT _ _ Run).
+exact(Yap _ _(proj1 system_account_index_name)(after_block_read,s)(proj1 Ms)KF _ _ Run).
- intros a[Lo|[E|(_&Below&Frontier&_&Gap)]]End.
+exact(Keep a Lo End).
+apply Keep;[|exact End];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct(Yxd input ctxt s0 k s t lower a hp nib ret D Site U P Time H A ltac:(lia)
Frontier Nib(Gap nib HeadNib)Run)as(_&_&_&_&_&_&_&_&Same).
exact(Same a(N.le_refl _)End).
Qed.
End QbTf.

Module QbTg.
Import QcB QdE.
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
Import QbMb QbTe QvS QbTf Qcw Qar QT QU Qan QrP QaC QlK QOd QQ QbT QsN QnT Qab Qai QJ Qaa QN QG Qd0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YgJh input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kbuf address lo items key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t/\R t.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
split.
2:{ exact(YgJe input ctxt s0 k s t ret lower bs pl rows n bo arr tx prior log kbuf address(BuilderKeyBuffer buf)msg fence first lo items
D Root U P Run Time ltac:(lia)B L key Phase Block Addr Rows). }
refine(Yfxa bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head
(Yh guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)Tables Phase Block Addr Run).
intros x y rv AtW Gx Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Hit)as(bs' &nib&BG&Nib&_).
pose proof(Ykc input ctxt s0 k sys after_block_read x D Sys
(Qaa.Yn _ _ _ _ _ _ Path AtW))as Eq.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Cut.
exact(YgJg input ctxt s0 k lower head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D Map Hit U P Gx PL B ltac:(lia)O BA Low Sponge Nib(Order nib(eq_trans(eq_sym Eq)Nib)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib))Read ltac:(lia)).
Qed.
End QbTg.

Module QbTh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbK QbNE QT Qa3 QU QQ4 Qap QbEX QFs Qdo QQ QnT Qab Qai Qg7 Qcg QJ QJ8 QaI QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Import SourceSemantics.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Local Example query_keys:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
call_global_check k(enabled(YFd k))query)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example query_scratch:arena_check Yde0 query=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgJi input ctxt s0 k en result target rv lower bs pl rows n bo arr tx log builder msg fence first ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start query en ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true en tx target ->
Ya en(strlit "addr")target ->YH ev ->Ya3 en ev rec ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(query,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->
Ya3 result ev rec.
Proof.
intros D start Map At R Phase Key Fr Live U P Run Time.
pose proof(path_mapped _ _ _ _ Map At)as M.
pose proof Live as(_&_&_&base&h&cap&fp&sp&_&_&_&_&_&_&_&Ptr&_&_&_&Bound).
refine(Yfyj en result ev rec(w2n ev)Fr(N.le_refl _)_ _ Live).
- intros k0 In;pose proof(proj1(List.forallb_forall _ _)query_keys k0 In)as G.
apply orb_true_iff in G as[G|G].
+apply bool_decide_spec in G;subst k0;rewrite Ptr.
pose proof(Yoz Yqa(@Yso(YlB sp)_) (@YCx(YlB sp)(YTK sp)_)Yddz Yddx(@Yddy HostMemory.HostMemory sp))as Env.
exact(YpB _(YTK sp)_ Env _ query_scratch en result _ M Ptr Run Logic.I).
+exact(YbG k0 _(@YmP _ k0)_ G en result _(proj1 M)Run).
- intros a A;exact(Yfa1 input ctxt s0 k en result target rv a sp lower bs pl rows n bo arr tx log builder msg fence first
D At R Phase Key Ptr ltac:(lia) (N.le_trans _ _ _(proj1 Fr)A)U P Run Time).
Qed.
End QbTh.

Module QbTi.
Import QcB QdE.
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
Import QbTg QvS Qqp QDI Qar QT QU Qan QrP QaC QQ QbT QsN QnT Q47 Qab Qai QJ Qac Qaa QN QG Qawo Qawq Qd0 QbTC QbTh QbMb Qcg Qap QbTD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation body:=(Yh guestFn_set_storage).

Theorem YgJj input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
account_key_phase true s tx target ->YeS s bs target ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin,(YEL s ->YEL en) /\(forall ev rec,YH ev ->Ya3 s ev rec ->Ya3 en ev rec) /\
mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
evaluate(YeKp,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgIx s t target kb ret M Addr Key Run)
as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgJh input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(Yif s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
exists en,fin;split;[exact Width|split].
{ intros ev rec Fr Live.
apply(Yqi after en ev rec Frame).
exact(YgJi input ctxt s0 k account after target v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec
D Map(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))
(account_key_phase_frame true s account tx target Entry Phase)Arg Fr
(Yqi s account ev rec Entry Live)U P Read ltac:(lia)). }
refine(conj _(conj(MoveG after en Frame Ga)(conj(MoveR after en Frame Ra)
(conj Ad(conj K(conj _(conj Tail Exit))))))).
- pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))].
- destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot).
Qed.
End QbTi.

Module QbTj.
Import SourceSemantics.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QvS Qb9C Qb8y Qbd Qar QY QT QU Qau Qb9A Qb8n QOX Qan QrP QZ Qaj Q7L Qg6 QaC QaH QQ QcB QsN Qbb Qab Qai Qbs Q2b QJ Qb9 Qcq QlS Qaa Qaij QaI QN Qaq Qas QG Qb9B Qarp QaQ Qad Qbt QeP Qcp Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Lemma YgJk {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YcG s bs ->
(w2n key+20<=w2n bs \/ (w2n Yz<=w2n key/\ w2n key+20<=dimword 64)) ->
YeS s bs key.
Proof.
intros RM Index[Low|High];[right|left;exact(conj Index High)].
destruct RM as(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct Index as(hb&b&Hb&Sb&Rb&Wb).
unfold Yo in Hb;rewrite H in Hb;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaR s base)specs items ->List.In spec specs ->
Yan s base(record_offset spec)(Yx q) ->YaP s hp q ->Yau q=20 ->Y69 hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybl s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya7 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaF])old YaF b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma YgJl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YeS s bs key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YcG t bs.
Proof.
intros RM[(Index&High&Fit)|Low]M Addr Run.
- exact(proj2(Y7g s t bs pl rows n bo arr tx log builder msg fence first key ret RM Index High Fit M Addr Run)).
- exact(proj2(YddU s t bs pl rows n bo arr tx log builder msg fence first key ret RM Low M Addr Run)).
Qed.
Theorem YgJm input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=Yf5R s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
YEr s X ->evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YcG s bs ->YcG t bs.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Index.
pose proof Rs as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
destruct RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Limit&BT&TF&FM&MF&FH&_&_&Block&_&_&Group&_).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YR guestAst _ s0 Decl)).
pose proof(Yae _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yho Yco s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct Index as(hb&b&Hb&Sb&Rb&Wb).
unfold Yo in Hb;rewrite H in Hb;injection Hb as<-.
destruct(Ybl s bs(block_rows++[YaF])old YaF Block
ltac:(apply in_or_app;right;left;reflexivity))as(pr&actual&po&Eq&Sa&_).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Same:b=actual)by(apply(Ya7 s hp hp b actual(proj1 Rb)(proj1(proj1 Group actual I)));clear -Sb Sa;change(Yan s bs 72(Yx actual))in Sa;pose proof(proj2 Sb);pose proof(proj2 Sa);congruence).
subst actual.
assert(Live:Yf5E s bs pl rows n bo arr tx log builder msg fence first L b).
{ exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|apply in_or_app;now right]]. }
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(Keep:forall base len a,X base len ->YB base len a ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros base len a Part C B Sz Max Lw.
apply(Yf5Q input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists base,len;auto|exact Cache|exact Run|exact Time]. }
assert(Row:forall base len a,YZ b base len ->YB base len a ->memory t a=memory s a).
{ intros base len a Sg C.
assert(Fp:Yec5 s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ right;right;right;right;exists b,base,len;split;[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|apply in_or_app;now right]]|auto]. }
pose proof(Yf4P s bs pl rows n bo arr tx log builder msg fence first kbuf a
(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))ltac:(lia)Fp)as B.
destruct(Yf5P s bs pl rows n bo arr tx log builder msg fence first kbuf hp b base len H
ltac:(destruct Live as(h&os&fs&ws&Data);left;exists h,os,fs,ws,L;exact Data)Sg)as(Lb&Sz&Hi).
apply(Keep base len a);[left;right;right;right;right;exists b;auto|exact C|exact Lb|exact Sz|exact Hi|lia]. }
exists top,b;split;[exact P|split].
- unfold Yan,Yj;rewrite D.
pose proof(w2n_lt hp);rewrite(Keep bs 80(bs+n2w 72)%w);[exact Sb|left;left;auto|unfold YB;rewrite Yq by lia;lia|lia|lia|lia|rewrite Yq by lia;lia].
- split;[|exact Wb];split;[|exact(proj2(Yep s t hp b Rb D Byte Row))].
destruct(proj1 Rb)as(B&Width&Wide&Rep).
split;[exact B|split;[exact Width|split;[exact Wide|]]].
exact(Yly s t hp top _ _ _(table_lanes b)_ Rep(proj1 Span)Width eq_refl D Byte Row).
Qed.
End QbTj.

Module QbTk.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbg QOJ QanM QmY QT QtS Qzu QeA QjV Qao Qac Qjh QN Qa2.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition prefix_call f:=List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["stack_pop";"u256_to_be32";"is_warm_storage_key";"charge_gas"]) ||arithmetic_reader 8 f.
Definition YgJn(p:prog 64):=match p with
|Seq(If _(Call _ f _)Skip)_=>bool_decide(f=strlit "warm_storage_key")
|_=>false end.
Definition YgJo:=Eval vm_compute in match first_mark_before_call YgJn(strlit "warm_storage_key")
opcode with Some p=>p|None=>Skip end.
Local Example warm_checked:contextual_prefix_check(fun _=>false)YgJn prefix_call opcode=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgJp {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=Yi ->P(Yl h) ->
YlC opcode h P prefix_call ->
lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->
P(Yl x).
Proof.
intros C Init Calls At Here.
destruct(Yyh YgJn(strlit "warm_storage_key")opcode
YgJo h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Ydte _ h P(fun _=>false)YgJn prefix_call _ _ _ _ C
ltac:(intros p Bad;discriminate)Calls Prefix warm_checked(lr0 _ _)Init)as Ready.
unfold YgJo in Rest.
apply YeD in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]].
- contradiction.
- apply YFo in Branch;destruct Branch as[[->_]|(w&_&B)];[contradiction|].
destruct(negb _)in B.
+destruct(call_leaf _ _ _ _ _ B)as(_& ->);exact Ready.
+exfalso;refine(YmZ _ _ _ _ _ _ _ B Here);vm_compute;reflexivity.
- exfalso;refine(YmZ _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.

Definition Y3o f:=prefix_call f||bool_decide(f=strlit "warm_storage_key").
Definition YgJq:=YuS(strlit "original").
Definition YoM:=Eval vm_compute in match first_mark_before_call YgJq(strlit "get_storage_original")
opcode with Some p=>p|None=>Skip end.
Local Example original_checked:contextual_prefix_check(fun _=>false)YgJq Y3o opcode=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgJr {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=Yi ->P(Yl h) ->
YlC(Yh guestFn_op_sstore)h P Y3o ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->
P(Yl x) /\site=YoM.
Proof.
intros C Init Calls At Here.
destruct(Yyh YgJq(strlit "get_storage_original") (Yh guestFn_op_sstore)
YoM h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Ydte _ h P(fun _=>false)YgJq Y3o _ _ _ _ C
ltac:(intros p Bad;discriminate)Calls Prefix original_checked(lr0 _ _)Init)as Ready.
unfold YoM in Rest.
apply YgU in Rest;destruct Rest as[[-> ->]|(b&ls&rt&v&u&_&_&_&_&Later)].
- split;[exact Ready|reflexivity].
- exfalso;refine(YmZ _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QbTk.

Module QbTl.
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
Import QbTk QT QU QtS Qzu QjV Qao QJ QN Qa2 Qzw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition YSO:=match YoM with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_args:list(exp 64):=[Var Local(strlit "target");Var Local(strlit "key")].

Lemma YMM {F}(h x:state 64 F)site args:
lreach opcode h site x ->YN site(strlit "get_storage")args ->
site=YSO/\
exists prior p ls rt v z,lreach opcode h YoM prior/\
YN YoM(strlit "get_storage_original")read_args/\
QJ.entry_call prior(strlit "get_storage_original")read_args p ls rt/\
evaluate(p,set_locals ls(dec_clock prior))=(Some(panSem.Return v),z) /\
x=set_var(strlit "original")v(set_locals(locals prior)z).
Proof.
intros At Here.
destruct(Yyh YgJq(strlit "get_storage")opcode
YoM h x site args eq_refl At Here)as(mid&Prefix&Rest).
unfold YoM in Rest.
apply YgU in Rest;destruct Rest as[[->_]|(b&ls&rt&v&u&En&Call&_&_&Later)].
{ destruct Here as[Bad _];discriminate. }
apply YgU in Later;destruct Later as[[-> ->]|(p&l&r&w&z&_&_&_&_&Next)].
- split;[reflexivity|exists mid,b,ls,rt,v,u].
split;[exact(YCp _ _ _ _ _ Prefix)|].
split;[split;reflexivity|exact(conj En(conj Call eq_refl))].
- exfalso;refine(YmZ _ _ _ _ _ _ _ Next Here);vm_compute;reflexivity.
Qed.

Lemma YgJs {F}(x:state 64 F)target args p ls rt:
code x=Yi ->Ya x(strlit "target")target ->
YN YSO(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
p=(Yh guestFn_get_storage) /\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T[_<-] (vs&A&L&_).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold Ya in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],((Yh guestFn_get_storage),Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split;[reflexivity|unfold Ya;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End QbTl.

Module QbTm.
Import Qas QcB QdE.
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
Import QGb Qjg QbSR QvS Qqp QDI QbNB QbNA QbND Qb9C Qar QT QU Qan QrP QaC QlK QQ Qa8 QsN Q47 Qab Qai Q2b QfW QJ Qcd Qac Qaa QN QG Qaz QbNN Qby Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgJt {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeS c bs addr ->
(forall before last,reached original c Yco before ->Ya before(strlit "addr")addr ->
YbF before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Yco,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->G last/\R last) ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->G t/\R t.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YZB original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Move c t Frame(conj Gc Rc)).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(Yfyc head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(Yif c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Move done_ t Exit).
pose proof(Yfyi mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(YcK c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(Yif c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcK marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Yco,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YD2 _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YgJu input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YeS c bs addr ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items item ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
Yav(YIS pl)item ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->G t/\R t.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep HeadNib InputGap Gc Rc Run Time.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YgJt head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Ykc input ctxt s0 k sys Yco before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(Yf5T input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib) (eq_trans HeadNib Nib)_ _ Read End).
- destruct KeyOrd;lia.
- apply(YFR input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready InputGap).
rewrite Read;exact End.
- apply(YFR input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Yfya before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QbTm.

Module QbTn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbg QbTk QbHk QT Qvz QAT Qak Qzw Qh3 QQ Qbc Qii Qao QJ QN QaZ Qa2 QeV Qaz Qby.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Local Lemma YgJv {F}(s:state 64 F)b ls rt v z ev args:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
QJ.entry_call s(strlit "stack_pop")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
globals z=globals s/\memaddrs z=memaddrs s/\be z=be s/\code z=code s/\forall a,a<>(ev+n2w 16)%w ->memory z a=memory s a.
Proof.
intros C Ev En Run.
pose proof(Qh3.lookup_body s _ _ _ _ _ _ _ _ C En YeXf)as ->.
pose proof Run as Run';cbn[Yh guestFn_stack_pop body]in Run'.
destruct(returned_decl _ _ _ _ _ _ _ Run')as(sv&_&Read&_&_).
destruct(ld1 _ _ sv Read)as(ad&_& ->).
destruct(YEq(set_locals ls(dec_clock s))z ev(match memory s ad with Word w=>w end)v Ev ltac:(change(eval(set_locals ls(dec_clock s))(Yba(strlit "ev")16)=Some(Val(memory s ad)))in Read;rewrite Read;destruct(memory s ad);reflexivity)Run)as(Gz&_&Mz).
destruct(evaluate_invariants _ _ _ _ Run)as(Dz&_&Bz&_).
repeat split;try assumption;try exact(evaluate_code_invariant _ _ _ _ Run).
Qed.

Definition YgJw(ev a:word 64):=
a=(ev+n2w 16)%w \/a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w.

Theorem YIC {F}(h x z:state 64 F)ev kb bs site f args body ls rt v:
mapped h ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=dimword 64 ->
lreach opcode h site x ->YN site f args ->prefix_call f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
globals z=globals x/\
((forall a,~YgJw ev a ->memory z a=memory x a) \/
YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52).
Proof.
intros M Key Fit Room At Here Allow En Run Ex Sk.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
unfold prefix_call in Allow;apply orb_true_iff in Allow as[Names|Read].
2:{ destruct En as(vs&_&Lk&_);rewrite C in Lk.
pose proof(YbQ 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z _ C Run)as Eq.
split;[exact(f_equal snd Eq)|left;intros a _;rewrite(f_equal fst Eq:memory z=memory x);reflexivity]. }
apply existsb_exists in Names as(q&I&E);apply bool_decide_spec in E;subst q.
cbn[List.map List.In]in I;destruct I as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YgJv x body ls rt v z ev args C Ex En Run)as(G&_&_&_&W).
split;[exact G|left;intros a N;apply W;intro Eq;apply N;now left].
- destruct(YwS guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit At Here En Run Logic.I)as(G&W).
split;[exact G|right;now left].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
destruct(YLw(set_locals ls(dec_clock x))z v(YE bs)C Sk Room Run)as(G&_&_&_&W&_).
split;[exact G|right;right;exact W].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QAT.charge_lookup)as ->.
destruct(YJV(set_locals ls(dec_clock x))z ev v Ex Run)as(G&W).
split;[exact G|left;intros a N;apply W;intro Eq;apply N;right;auto].
Qed.
End QbTn.

Module QbTo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbHi QbHj QbTn QZ Qap QFG QdH Qa8 Qbc QaI QN Qaz Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.

Lemma YuB ev a:
YH ev ->YgJw ev a ->w2n Yz<=w2n a.
Proof.
intros(Start&Top&_) [->|[->| ->]];change scratchStart with(w2n Yz)in Start;
change scratchEnd with 2965299200 in Top;
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YgJx {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev(kb:word 64)a b:
YH ev ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx ->
Ydb x bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yam z bs pl rows n bo arr tx log builder msg fence first ->
memaddrs z=memaddrs x ->be z=be x ->
((forall addr,~YgJw ev addr ->memory z addr=memory x addr) \/
YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52) ->
exists c d,Ydb z bs pl rows n bo arr tx log builder msg fence first ev c d.
Proof.
intros Fr Lo Hi Order Links Rz D B Effect.
pose proof Links as(Rx& (hp&Car) &L).
destruct Effect as[Stack|[Key|Sk]].
- pose proof(YZp x bs pl rows n bo arr tx log builder msg fence first ev kb a b Links Lo Hi)as Q.
assert(Safe:forall p,QbHi.link_cell msg ev p ->~YgJw ev p).
{ intros p Link Bad.
pose proof(QbHi.link_bounds x bs pl rows n bo arr tx log builder msg fence first ev kb Rx Fr Lo Hi p Link)as(_&Bound).
destruct Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
destruct Bad as[->|[->| ->]];rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(QbHi.cold_step bs msg ev kb Lo Hi x z(YgJw ev)Q D B Stack Safe(fun p H=>or_introl(YuB ev p Fr H)))as(fl&a' &b' &New&_).
exists a',b';split;[exact Rz|split;[now exists fl|]].
exact(QbHi.links_keep msg ev x z L(fun p Link=>Stack p(Safe p Link))).
- pose proof(YZp x bs pl rows n bo arr tx log builder msg fence first ev kb a b Links Lo Hi)as Q.
set(W:=fun p:word 64=>~(w2n p+8<=w2n kb \/w2n kb+32<=w2n p)).
assert(Safe:forall p,QbHi.link_cell msg ev p ->~W p).
{ intros p Link Bad;apply Bad;right.
pose proof(QbHi.link_bounds x bs pl rows n bo arr tx log builder msg fence first ev kb Rx Fr Lo Hi p Link).
destruct Order;lia. }
destruct(QbHi.cold_step bs msg ev kb Lo Hi x z W Q D B(fun p N=>Key p(NNPP _ N))Safe(fun p H=>or_intror H))as(fl&c&d&New&_).
exists c,d;split;[exact Rz|split;[now exists fl|]].
exact(QbHi.links_keep msg ev x z L(fun p Link=>Key p(NNPP _(Safe p Link)))).
- destruct(YdD3 x z bs pl rows n bo arr tx log builder msg fence first ev hp a b Rx Car L Fr Order D B Sk)as(New&Lz).
exists a,b;split;[exact Rz|split;[now exists hp|exact Lz]].
Qed.
End QbTo.

Module QbTp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Qbd QY QT QU QZ QaH QQ Qbb QeI Qb9 Qoh Qbj QaI QN Qaq Qas Qnw QaQ Qbt QaW.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Theorem YgJy {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YbW s bs tx ->(Yj s tx 24=Word tab \/Yj s msg 160=Word tab) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbW t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Member:exists r,List.In r((old++fresh)++warm) /\Yx r=tab/\Yau r=52).
{ destruct Field as[Field|Field].
- set(spec:=Build_record_table 24 52 56 32).
assert(Mem:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(Ybl s tx tx_rows fresh spec Tx Mem)as(pre&r&post&Ef& ((_&Cell) &Size&_)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt|].
change(Yj s tx 24=Word(Yx r))in Cell;split;[congruence|exact Size].
- set(spec:=Build_record_table 160 52 56 4).
assert(Mem:List.In spec message_access_rows)by(right;left;reflexivity).
destruct(Ybl s msg message_access_rows warm spec Warm Mem)as(pre&r&post&Ef& ((_&Cell) &Size&_)).
exists r;split;[apply in_or_app;right;rewrite Ef;apply in_elt|].
change(Yj s msg 160=Word(Yx r))in Cell;split;[congruence|exact Size]. }
destruct Member as(r&Ir& <- &Size).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YoS s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ykj s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yj.
apply(W base len _ L Le End(proj1(Yfg _ _)Away base len Own));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
apply(Ydbo s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp(proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(YaR s base)rs items ->List.In rw rs ->
Yan s base(record_offset rw)(Yx q) ->List.In q((old++fresh)++warm) /\Yau q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(Ybl s owner rs items rw Bind Member)as(p&actual&z&Eq& ((_&Sc) &Wi&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya7 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual I)));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q((old++fresh)++warm) /\Yau q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find YaF _ old bs ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find(Build_record_table 8 20 24 32)_ fresh tx ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq&Width).
assert(Ne:Yx r<>Yx q)by(intro Eq;pose proof(Ya7 s hp hp r q Ready(proj1 Row)Eq)as ->;change(Yau q=52)in Size;lia).
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(Yfg _ _)(proj2 Group r q Ir Iq Ne)b len Seg)C).
Qed.
End QbTp.

Module QbTq.
Import Qzw.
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
Import Qeb QbTp QhE Qb8 QY QT QBn QU Qun QdI FirstDirectRows Qvz QB8 Qap QFG QQ Qa8 QgD Qaw QaD Qaiw QeI Qgr Qac Qbz QaI QN Qas Qaz Qby QFg QaQ Qbt QaW Qay.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Lemma YgJz {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeT c fl ev a b ->Ybg c ev msg ->Yaj bs tx ->
Yam c bs pl rows n bo arr tx log builder msg fence first ->
YbW c bs tx ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
YbW t bs tx.
Proof.
intros M Fr Ev Sk Car Links Order Rx Idx Run.
pose proof(proj1 M)as C.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDP in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YEU c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjp c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhH c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHm c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdD3 c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yit c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbC _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeYy x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yx b=tab)by(rewrite Pb1;unfold Yaa;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yx b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8t x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)
by exact(YhH z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Final:Yl(YcQ c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
apply(YdM u2 _ bs tx Final).
refine(YgJy e u2 bs pl rows n bo arr tx log builder msg fence first tab _ _ v2 Re _ _ Me T K V Run2).
- apply(YdM z1 e bs tx eq_refl).
exact(YddR c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1
(YdM c c1 bs tx eq_refl Idx)(proj1 Order)(proj2 Order)G1 D1 B1 U1).
- right;rewrite<-Tb;exact Field.
Qed.

Lemma YgK0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YbW s bs tx ->mapped s ->Ya s(strlit "k")key ->
evaluate(YdX 24 "k",s)=(None,t) ->YbW t bs tx.
Proof.
intros G Idx M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t(record_offset row) "k" tx(Yx item)key(proj1 M)TG Slot Key Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).

assert(SlotE:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
apply(YdM fin t bs tx Exit).
exact(YgJy en fin bs pl rows n bo arr tx log builder msg fence first _ _ _ rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)
(YdM s en bs tx Entry Idx)(or_introl SlotE)Me T K V Body).
Qed.
End QbTq.

Module QbTr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QGb Qjg QvS Qqp QbN0 QbTk QbTn QbTo QDI QbN7 Qar QT Qa3 Qun Qvz QrP Qap Qh3 QaC QeA QdH QQ Qa8 QsN Q47 Qab Qao Qac Qag QN Qa2 Qaz Qby Qae Qbc QJ QeI QbTq Qgr.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YgK1 {F}(head h:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
G h ->R h ->YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall x site args,lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
G x/\R x/\YbF x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
(forall addr,YeS h bs addr ->YeS x bs addr) /\site=YoM) /\
(forall x site args body ls rt v z,lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->(G z/\R z) /\(YbW x bs tx ->YbW z bs tx) /\
(exists c d,Ydb x bs pl rows n bo arr tx log builder msg fence first ev c d)).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u/\R u/\
YbF u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
forall addr,YeS h bs addr ->YeS u bs addr).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z Eq(Sl&E&Gu&Ru&Cu&K).
split;[rewrite(f_equal(@memory 64 _)Eq:memory z=memory u);exact Sl|].
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(YcN u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[exact(YcK u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yif u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(split;[intros;reflexivity|exact(conj Ev(conj Gh(conj Rh(conj Ch(fun addr A=>A)))))]).
set(Q:=fun u:state 64 F=>P u/\exists c d,Ydb u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,Yl z=Yl u ->Q u ->Q z).
{ intros u z Eq(Prior&c&d&L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(YoB u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
assert(PrefixSlab:forall(u z:state 64 F),
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) ->
((forall ptr,~YgJw ev ptr ->memory z ptr=memory u ptr) \/
YdH u z(w2n kb)32 \/YdH u z(w2n(YE bs))52) ->
forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory z ptr=memory h ptr).
{ intros u z Prior[S|[W|W]]ptr L H;rewrite<-(Prior ptr L H).
- apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
assert(Calls:YlC opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ(Yl u)u eq_refl Pre)as((Sl&E&Gu&Ru&Cu&K) &c&d&Lu).
destruct(YIC h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
Visit Call Allowed En Run E(All q u Visit))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YfyG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z
prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)
as(Gz&Rz&Kz&Cz).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia.
- apply(MoveQ z(Yl z)eq_refl).
split;[split;[exact(PrefixSlab u z Sl Eff)|]|];[exact(conj(eq_trans(f_equal(fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)
(conj Gz(conj Rz(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))))))|].
pose proof Rz as(_& (_&_&_&_&_&Tables&_) &_).
exact(YgJx u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Whole:YlC opcode h P Y3o).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(Sl&E&Gu&Ru&Cu&K).
unfold Y3o in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(YIC h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
Visit Call Prefix En Run E(All q u Visit))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YfyG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z
prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)
as(Gz&Rz&Kz&Cz).
+destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia.
+apply(Move z(Yl z)eq_refl).
split;[exact(PrefixSlab u z Sl Eff)|].
split;[rewrite Gl;exact E|exact(conj Gz(conj Rz(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))))) ].
- apply bool_decide_spec in Warm;subst f.
pose proof(YgJp h u Q q argv(proj1 M)(MoveQ h(Yl h)eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ(Yl u)u eq_refl Ready)as(_&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En YwC)as ->.
set(en:=set_locals ls(dec_clock u))in*.
destruct(YfyV head en z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mu Fr E(All q u Visit) (Yit u en fl ev c d eq_refl Car)L
Order PL Gap After O BA Low(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u en eq_refl Gu)
(YcN u en bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Run)
as(Wz&Gz&Rz&Kz&Cz).
apply(Move z(Yl z)eq_refl).
split;[intros ptr Lp Up;rewrite(Wz ptr ltac:(lia)Up);exact(Sl ptr Lp Up)|].
split;[exact(eq_trans(YbG(strlit "ev")_(Ybx _ 8)_ warm_ev en z _(proj1 Mu)Run)E)|].
split;[exact Gz|split;[exact Rz|split]].
+exact(Cz ws cache kb(YcK u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)).
+intros addr A;exact(Kz addr(Yif u en bs addr eq_refl(K addr A))). }
split.
2:{ intros u q argv bdy ls rt v z Visit Call En Run.
pose proof(YgJp h u Q q argv(proj1 M)(MoveQ h(Yl h)eq_refl Qh)Calls Visit Call)as Ready.
pose proof(Whole q u(strlit "warm_storage_key")argv bdy ls rt Visit Call eq_refl En z v Run(proj1 Ready))as Post.
destruct(Move(Yl z)z eq_refl Post)as(_&_&Gz&Rz&_).
split;[exact(conj Gz Rz)|split].
2:{ exact(proj2(MoveQ(Yl u)u eq_refl Ready)). }
intros Iu.
destruct(MoveQ(Yl u)u eq_refl Ready)as((_&E&_) &c&d&Tables& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En YwC)as ->.
set(en:=set_locals ls(dec_clock u))in*.
exact(YgJz en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v Mu Fr E
(All q u Visit) (Yit u en fl ev c d eq_refl Car)L Order
(Ycl u en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables)
(YdM u en bs tx eq_refl Iu)Run). }
intros x site args At Here.
destruct(YgJr h x P site args(proj1 M)(Move h(Yl h)eq_refl Initial)Whole At Here)as(End&Shape).
destruct(Move(Yl x)x eq_refl End)as(Sl&_&Gx&Rx&Cx&Kx).
split;[exact Sl|].
exact(conj Gx(conj Rx(conj Cx(conj Kx Shape)))).
Qed.

Theorem YgK2 {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
G h ->R h ->YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
G x/\R x/\YbF x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
(forall addr,YeS h bs addr ->YeS x bs addr) /\site=YoM.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch.
exact(proj1(YgK1 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch)x site args).
Qed.
End QbTr.

Module QbTs.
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
Import Qbg Q0R QbTk QdZ QY QT QU Qzu QAT QZ Qap QlI QQ QjV Qao QJ Qag Qjh QN Qa2 Qay Qzw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma YgK3 {F}(h x:state 64 F)ev cm target kb:
mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sstore)h YoM x ->
Ya x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(Ytu ev Fr)as(End&Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[Yh guestFn_op_sstore body]in L.
apply YeD in L;destruct L as[[E0 _]|[L|(u&Require&L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0&_);discriminate E0|].
assert(Data:Yy u=Yy h).
{ destruct(YbC _ _ _ _ _ Require Logic.I)as(vs&pc&ls&rt&val&mid&Args&Look&Call&_& ->).
rewrite C in Look.
exact(YbQ 8(strlit "require_not_static")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock h))mid _ C Call). }
pose proof(f_equal fst Data:memory u=memory h)as Mu.
pose proof(f_equal snd Data:globals u=globals h)as Gu.
pose proof(evaluate_code_invariant _ _ _ _ Require)as Cu.
pose proof(proj1(evaluate_invariants _ _ _ _ Require))as Du.
apply YgU in L;destruct L as[[E0 _]|(b0&ls0&rt0&v0&z0&En0&Run0&_&_&L)];[discriminate E0|].
destruct(YeXg u b0 ls0 rt0 v0 z0 ev(eq_trans Cu C)ltac:(now rewrite Gu)En0 Run0)as(G0&D0&B0&C0&M0).
set(x0:=set_var(strlit "kv")v0(set_locals(locals u)z0))in L.
apply YgU in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[discriminate E0|].
destruct(YeXg x0 b1 ls1 rt1 v1 z1 ev(eq_trans C0(eq_trans Cu C))
ltac:(change(FLOOKUP(globals z0)(strlit "ev")=Some(ValWord ev));now rewrite G0,Gu)En1 Run1)as(G1&D1&B1&C1&M1).
change(globals z1=globals z0)in G1;rewrite G0,Gu in G1.
change(memaddrs z1=memaddrs z0)in D1;rewrite D0,Du in D1.
change(code z1=code z0)in C1;rewrite C0,Cu in C1.
assert(Keep:forall a,a<>(ev+n2w 16)%w ->memory z1 a=memory h a).
{ intros a A;rewrite M1 by exact A;change(memory z0 a=memory h a);now rewrite M0,Mu. }
set(x1:=set_var(strlit "new_value")v1(set_locals(locals x0)z1))in L.
apply YlP in L;destruct L as[[E0 _]|(v2&Ev2&_&L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as<-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0&_);discriminate E0|].
destruct(YeXi x2 x3 _ _ kb(eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia)E3)as(G3&D3&B3&C3&L3&M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yj x3 ev 112=Word cm).
{ unfold Yj;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite Keep;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:Yj x3 cm 32=Word target).
{ assert(A:w2n(cm+n2w 32)%w=w2n cm+32)by(rewrite Yq by lia;reflexivity).
unfold Yj;rewrite M3 by(rewrite A;lia);change(memory z1(cm+n2w 32)%w=Word target).
rewrite Keep;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite A,Off in E by lia;lia]. }
apply YlP in L;destruct L as[[E0 _]|(v4&Val&_&L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(Yfau x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 YHy=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold Ya;lazymatch type of L with lreach ?root _ _ _=>
rewrite(YiH(strlit "target")root _ _ _ ltac:(vm_compute;reflexivity)L)end.
lk;reflexivity.
Qed.

Lemma YLO {F}(x:state 64 F)target args p ls rt:
code x=Yi ->Ya x(strlit "target")target ->
YN YoM(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
p=(Yh guestFn_get_storage_original) /\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T[_<-] (vs&A&L&_).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold Ya in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_storage_original")=
Some([(strlit "addr",One);(strlit "key",One)],((Yh guestFn_get_storage_original),Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split;[reflexivity|unfold Ya;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End QbTs.

Module QbTt.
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
Import QvS Qb8R Qb9C Qb8y Qbd Qar QT Qau Qb9A Qb8n QOX Qan QrP Qaj QaC QQ QcB Qab Qai Q2b QJ QeI Qcq Qaa QN Qaq QG Qb9B Qarp QaQ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgK4 input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=Yf5R s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
YEr s X ->evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YbW s bs tx ->YbW t bs tx.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Idx.
pose proof Rs as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&_).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YR guestAst _ s0 Decl)).
pose proof(Yae _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yho Yco s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(J:24<=YJ)by(vm_compute;discriminate).
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(W:forall b len a,X b len ->YB b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(Yf5Q input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(Keep:forall a,Yf5F s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a).
{ intros a I.
assert(Fp:Yec5 s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r&b&len&Rw&Sg&C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h&os&fs&ws&Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(Yf4P s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)Fp)as B.
destruct I as[C|[C|[C|[C|(r&b&len&Lr&Sg&C)]]]].
+apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W log YJ a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+destruct(Yf5P s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h&os&fs&ws&Data);left;exists h,os,fs,ws,L;exact Data)Sg)as(Lb&Sz&Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
}
pose proof RM as(h&os&fs&ws&Lay).
pose proof(proj1 Lay)as H';pose proof(eq_trans(eq_sym H)H')as Eq;injection Eq as<-.
assert(Frame:forall a,Yf3E s bs tx msg os fs ws a ->memory t a=memory s a).
{ intros a I;apply Keep;destruct I as[C|[C|[C|(r&b&len&Ir&_&Sg&C)]]];[now left|right;now left|right;right;now left|].
do 4 right;exists r,b,len;split;[|auto];exists hp,os,fs,ws;split;[exact Lay|split;[exact Ext|apply List.in_or_app;now right]]. }
destruct Idx as((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb).
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply List.in_or_app;right;left;reflexivity).
destruct(Yf3F s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws false(Build_record_table 8 20 24 32)a Lay(or_introl eq_refl)ltac:(intros;cbn;tauto)ltac:(change(8+8<=72);lia)Sa Ra(proj1 Span)D Byte Frame)as(As&Ar).
destruct(Yf3F s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws true _ b Lay Bin ltac:(discriminate)ltac:(change(72+8<=80);lia)Sb Rb(proj1 Span)D Byte Frame)as(Bs&Br).
split;[exists top,a;exact(conj P(conj As(conj Ar Wa)))|exists top,b;exact(conj P(conj Bs(conj Br Wb)))].
Qed.
End QbTt.

Module QbTu.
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
Import QGb Qjg QbMb QbTj QbSR QvS Qqp QDI QbNB QbNA QbND QbTt Qaiu Qar QT QU Qan QrP QaC QlK QQ Qa8 QsN Q47 Qab Qai Q2b QfW QJ Qcd QeI Qac Qaa QN QG Qaz QbNN Qby Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgK5 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YeS c bs addr ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items item ->
G c ->R c ->YbW c bs tx ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YbW t bs tx.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 KeyOrd);lia).
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YZB original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(YdM c t bs tx Frame Idx).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(Yfyc head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(Yif c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(YdM done_ t bs tx Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:YbW marked bs tx).
{ split.
- exact(YddP mark marked bs pl rows n bo arr tx log builder msg fence first value Tk
(proj1(YdM c mark bs tx Entry Idx))Mk Write).
- exact(YgJl mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk
(Yif c mark bs addr Entry Key)Mk K Write). }
pose proof(Yfyi mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(Yif c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Yco,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YD2 _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
pose proof(Yn _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Ykc input ctxt s0 k sys Yco before D Sys Visit)as Eq.
assert(End:lower<=clock done_)by lia.
refine(YgK4 input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End(YdM marked before bs tx Next Ik)).
apply(YFR input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Yfya before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QbTu.

Module QbTv.
Import QcB QdE Qas Qb9C.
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
Import QGb Qjg QbTm QvS Qqp QbTr QbTs QDI QbNA Qiz Qar QY QT Qan QrP Qap QaC QdH QQ Qa8 QsN Q47 Qab Qai Qao QJ Qcd Qaa QN Qa2 QG Qaz Qby Qd0 Qae QeI QbTu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem YgK6 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yav(YIS pl)cache ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(YbW x bs tx ->YbW t bs tx).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YgK2 head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YgK3 h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(YLO x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(YgJu input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yif x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- intros Ix.
exact(YgK5 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yif x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(YdM x c bs tx eq_refl Ix)Run Time).
Qed.
End QbTv.

Module QbTw.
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
Import QbN6 QGb Qjg QbMc QbMb QvS Qqp QDI QbN5 QbNB QbND QbTq QbMu QbNC QbEi QbNI QbEg Qaiu Qar QT QBn QU Qbf QdI FirstDirectRows Qvz QrP Q7L Qg6 Qh3 QaC QQ Qa8 QsN Q47 Qab Q2b QfW QJ Qaiw QeI Qac QN Qa2 Qaz Qby QFg Qay.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YgK7 {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeS c bs addr ->YbW c bs tx ->
(forall before last,reached Yfv c Yco before ->Ya before(strlit "addr")addr ->
YbF before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Yco,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->YbW before bs tx ->YbW last bs tx) ->
G c ->R c ->evaluate(Yfv,c)=(Some(panSem.Return v),t) ->YbW t bs tx.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Idx Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Prefix:exists mid last,lreach Yfv c YBh mid/\
evaluate(YBh,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
Ya mid(strlit "addr")addr/\YeS mid bs addr/\YbF mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\(G mid/\R mid) /\YbW mid bs tx).
{ pose proof(proj1 M)as C;pose proof(proj1 Order)as BL.
cbn[Yfv Yh guestFn_get_storage body]in Run.
destruct(Ywr Yfv c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YDP)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YEU c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjp c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbC _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- split.
{ pose proof(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YhH c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHm c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YfyQ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(Yif c c1 bs addr eq_refl Key))as Kz.
exact(YfyR x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(YhH z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(Yif z1 x1 bs addr eq_refl Kz) (YQ _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YXt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
+pose proof(Y2t c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfyh head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
+split.
2:{ pose proof(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YhH c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
exact(YgK0 x1 mid bs pl rows n bo arr tx log builder msg fence first(YE bs)
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x1 Gx)
(YdM z1 x1 bs tx eq_refl
(YddR c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1
(YdM c c1 bs tx eq_refl Idx)BL(proj2 Order)G1 D1 B1 U1))
Mx(YaS _ _ _)Mark). }
refine(Yfyf head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcN z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YEa c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
}
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct Prefix as(mid&last&L&End&Close&A&Km&Cm& (Gm&Rm) &Im).
apply(YdM last t bs tx Close).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yfze Yfv c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(YdM mid last bs tx Frame Im).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(Yfyc head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(Yif mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(YdM done_ last bs tx Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:YbW marked bs tx).
{ split.
- exact(YddP mark marked bs pl rows n bo arr tx log builder msg fence first value Tk
(proj1(YdM mid mark bs tx Entry Im))Mk Write).
- destruct(Yif mid mark bs addr Entry Km)as[(Linked&Lo&Fit)|Heap].
+exact(proj2(Y7g mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk Linked Lo Fit Mk K Write)).
+exact(proj2(YddU mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk Heap Mk K Write)). }
pose proof(Yfyi mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(YcK mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(Yif mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcK marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read);[|exact(YdM marked before bs tx Next Ik)].
assert(Bound:clock(snd(evaluate(Yfv,c)))<=clock(snd(evaluate(Yco,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YD2 _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
End QbTw.

Module QbTx.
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
Import Qjg QvS QbNA QbEi QbTw QbTt Qar QT QU Qan QrP QaC QlK QQ Qa8 QsN Qab Qai Q2b QJ Qcd QeI Qaa QN QG Qaz QbNN Qby Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgK8 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yfv c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YeS c bs addr ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items item ->
G c ->R c ->YbW c bs tx ->evaluate(Yfv,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YbW t bs tx.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YgK7 head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key Idx _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut Ib.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Ykc input ctxt s0 k sys Yco before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(YgK4 input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End Ib).
- destruct KeyOrd;lia.
- apply(YFR input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Yfya before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QbTx.

Module QbTy.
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
Import QvS Qqp QDI QbNB QbEi QbNH QbNI Qar QT QU QrP QaC QQ Qa8 QsN Qab Q2b QfW QJ Qac QN Qa2 Qaz Qby Q47 QbND Qjg QGb QbN6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QbTC QbMb Qap Qcg Qaa QG Qcd Qai Qae QaV.

Theorem YgK9 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys Yfv c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->
YH ev ->Ya3 c ev rec ->
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeS c bs addr ->
G c ->R c ->evaluate(Yfv,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya3 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Stack builder G R Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(storage_read_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close&StackMid&A&Km&Cm&Gm&Rm).
apply(Yqi last t ev rec Close).
pose proof(StackMid ev rec Fr Stack)as Live.
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yfze Yfv c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Yqi mid last ev rec Frame Live).
- apply(Yqi done_ last ev rec Exit).
pose proof(YaO _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(YgIu input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws cache kb ev rec D Map Base Sys(Yn _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr
(Yqi mid mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid mark Entry Gm))
(YcK mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(Yif mid mark bs addr Entry Km)K Write Next Read ltac:(lia)).
Qed.
End QbTy.

Module QbTz.
Import QcB QdE Qb9C Qas.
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
Import QGb Qjg QbSR QvS Qqp QbTk QbTl QbTv QbTr QbTs QDI QbNA QbNO Qiz Qar QY QT QU Qan QrP Qap QaC QdH QQ Qa8 QsN Q47 Qab Qai Q2b Qao QJ Qcd Qac Qaa QN Qa2 QG Qaz Qby Qd0 Qae QeI QbTx Qcg QbTy QbTC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgKA input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
Yav(YIS pl)cache ->
 
(forall e z value,reached opcode h original e ->Ya e(strlit "addr")target ->
evaluate(original,e)=(Some(panSem.Return value),z) ->lower<=clock z ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory e ptr=memory h ptr) ->
G e ->R e ->G z ->R z ->YeS e bs target ->
YbF e ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(exists m fin,reached original e Yco m/\
evaluate(Yco,m)=(Some(panSem.Return value),fin) /\Yl z=Yl fin) ->
YeS z bs target/\exists next,
YbF z ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence items next/\ Yav(YIS pl)next) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(YbW x bs tx ->YbW t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya3 x ev rec ->Ya3 t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Miss Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YMM h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgK6 input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target YoM read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)
as((Gz&Rz) &_).
destruct(YgK2 head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b YoM read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YgK3 h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(YLO u target read_args op ol ort(Yc2 _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Next:YeS z bs target/\exists next,
YbF z ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence items next/\ Yav(YIS pl)next).
{ destruct(YZB original e e z target value(reached_root _ _) (Yc2 _ _ _ _(proj1 M)Visit)Addr Read)
as[Eq|(mark&marked&m&fin&ret&_&_&_&_&_&_&AtM&ReadM&Frame)].
- split;[exact(Yif u z bs target Eq(Keys target Key))|].
exists cache;exact(conj(YcK u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)(conj Sep InputGap)).
- exact(Miss e z value Original Addr Read Tz Slab
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Gz Rz(Yif u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)
(ex_intro _ m(ex_intro _ fin(conj AtM(conj ReadM Frame))))). }
destruct Next as(Kz&next&Cz&GapZ&InputNext).
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgJs x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split.
- exact(Yfzi input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(Yif z c bs target Close Kz)
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ HeadNib InputNext
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
- split.
+intros Ix.
exact(YgK8 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(Yif z c bs target Close Kz)
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
(YdM x c bs tx eq_refl Ix)Run Time).
+intros rec Base Bs Live.
exact(YgK9 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb ev rec D Map Base Sys(Yn _ _ _ _ _ _ Hit Body)
U P Work Bs ltac:(lia)Fr(Yqi x c ev rec eq_refl Live)
Ax(All _ _ At)Order PL Gap After O BA Low
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(Yif z c bs target Close Kz)
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
Qed.
End QbTz.

Module QbU0.
Import QcB QdE Qb9C Qas.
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
Import QGb Qjg QbTj QbSR QvS Qqp QDI QbNB QbNA QbND Qar QT QU Qan QrP Qg6 QaC QlK QQ Qa8 QsN Q47 Qab Qai Q2b QfW QJ Qcd Qac Qaa QN QG Qaz QbNN Qd0 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgKB input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ya c(strlit "addr")addr ->
Yaj bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YeS c bs addr ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items item ->Yav(YIS pl)item ->
(w2n addr+20<=w2n bs \/ (w2n Yz<=w2n addr/\ w2n addr+20<=dimword 64)) ->
(forall x y,reached original c Yco x ->Ya x(strlit "addr")addr ->
YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first ->G x ->R x ->
evaluate(Yco,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory c ptr) ->
exists next,YbF y ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence items next/\ Yav(YIS pl)next) ->
G c ->R c ->R t ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
YeS t bs addr/\exists next,
YbF t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence items next/\ Yav(YIS pl)next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Order PL Gap After O BA Low Key Cache Sep InputGap Position Grow Gc Rc Rt Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YZB original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- split;[exact(Yif c t bs addr Frame Key)|].
exists item;exact(conj(YcK c t ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cache)(conj Sep InputGap)).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(Yfyc head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(Yif c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
pose proof(Yfyi mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(Yif c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Yco,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YD2 _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
split.
+pose proof Rk as(_& (_&_&_&_&_&RM&_) &_).
pose proof Rt as(_& (_&_&_&_&_&RMt&_) &_).
pose proof(YgJl mark marked bs pl rows n bo arr tx log builder msg fence first addr value RM
(Yif c mark bs addr Entry Key)(path_mapped _ _ _ _ M AtMark)K Write)as Idx.
apply(YgJk t bs pl rows n bo arr tx log builder msg fence first addr RMt);[|exact Position].
apply(Ynh done_ t bs Exit).
pose proof(Yn _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as(_&_&_&nib&Nib&_).
pose proof(Ykc input ctxt s0 k sys Yco before D Sys Visit)as Eq.
refine(YgJm input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (NibOrder nib Nib)_ Read End
(Ynh marked before bs Next Idx)).
apply(YFR input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Yfya before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
+assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory c ptr).
{ intros ptr L H;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked), (Slab ptr L H).
rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c);reflexivity. }
destruct(Grow before done_ AtWitness Ab Cb Gb Rb Read End Keep)as(next&Cn&Sn).
exists next;exact(conj(YcK done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Cn)Sn).
Qed.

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
Import Qjg QvS QbTz QbNA Qar QY QT QU Qan QrP Qap QaC QdH QQ Qa8 QsN Qai Q2b Qao QJ Qcd Qaa QN Qa2 QG Qaz Qby Qd0 Qae QeI Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).


Theorem YgKC input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yav(YIS pl)cache ->
(w2n target+20<=w2n bs \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h Yco m ->Ya m(strlit "addr")target ->
YbF m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(Yco,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
exists next,YbF y ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence items next/\ Yav(YIS pl)next) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(YbW x bs tx ->YbW t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya3 x ev rec ->Ya3 t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Grow Gh Rh At Here En Run Time.
refine(YgKA input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib InputGap _ Gh Rh At Here En Run Time).
intros e z value Original Addr Read Tz Slab Ge Re Gz Rz Ke Ce _.
refine(YgKB input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low Ke Ce Sep InputGap Position _ Ge Re Rz Read Tz).
intros m y Visit Am Cm Gm Rm Eval Cut Post.
apply(Grow m y value(Yn _ _ _ _ _ _ Original Visit)Am Cm Gm Rm Eval Cut).
intros ptr L H;rewrite(Post ptr ltac:(lia)H);exact(Slab ptr L H).
Qed.
End QbU0.

Module QbU1.
Import QcB QdE Qb9C Qas Qb0K.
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
Import QbSS QbST QbSr Qjg QvS QbU0 QbNA Qar QY QT QU Qan QrP Qap QaC QlK QdH QQ Qa8 QsN Qai Q2b Qao QJ Qcd Qaa QN Qas Qa2 QG Qaz QbNN Qby Qad Qd0 Qae QcL QeI Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgKD input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yav(YIS pl)cache ->
(w2n target+20<=w2n bs \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h Yco m ->Ya m(strlit "addr")target ->
YbF m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(Yco,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
forall hp,Yo m hp ->
let X:=fun b len=>YIS pl b len \/YgGY m bs pl rows n bo arr tx log builder msg fence first items kb b len in
Yav X cache ->(forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
exists top next,Yo y top/\YbU y top ws next/\Yav X next) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(YbW x bs tx ->YbW t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya3 x ev rec ->Ya3 t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Grow Gh Rh At Here En Run Time.
refine(YgKC input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep.
pose proof(Yn _ _ _ _ _ _ Hit Site)as Visit.
pose proof(proj1 Cb)as(hp&HpPtr&_&Limit&_&Ready).
pose proof Work as(_&_&_&nib&Nw&_).
pose proof(Ykc input ctxt s0 k sys Yco m D Sys Visit)as Eq.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(YFR input ctxt s0 k sys m hp ws cache lower _ D Sys Visit U P HpPtr Limit Work Ready
(Yfya m bs pl rows n bo arr tx log builder msg fence first items ws cache kb Cb Sep)
ltac:(rewrite Read;exact End))as Sites.
pose proof(YgGZ m bs pl rows n bo arr tx log builder msg fence first items kb ws cache Cb Sep)as Old.
assert(BoundX:forall b len,YIS pl b len \/YgGY m bs pl rows n bo arr tx log builder msg fence first items kb b len ->
88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros base len[(-> & ->)|[I|[(-> & ->)|(-> & ->)]]].
+pose proof Rb as(_& (_&_&_&_&_& (q&_&_&_&Hq&_&_&BT&TF&FM&MF&FH&_) &_) &_).
unfold Yo in Hq;rewrite HpPtr in Hq;injection Hq as<-.
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia.
+destruct(YgGX head m bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items hp
Gb Rb HpPtr Sponge PL Before After O BA base len I)as(Lb&Sz&Hi&_);auto.
+pose proof Rb as(_& (_&_&_&_&_& (q&_&_&_&Hq&_&_&BT&TF&FM&MF&FH&_) &_) &_).
unfold Yo in Hq;rewrite HpPtr in Hq;injection Hq as<-.
change(2701132496<=w2n pl)in Sponge;destruct Order;lia.
+pose proof Rb as(_& (_&_&_&_&_& (q&_&_&_&Hq&_&_&BT&TF&FM&MF&FH&_) &_) &_).
unfold Yo in Hq;rewrite HpPtr in Hq;injection Hq as<-;lia. }
destruct(Grow m y value Site Addr Cb Gb Rb Read End Keep hp HpPtr
ltac:(intros b0 n0 c0 k0[I|I];[apply(InputGap b0 n0 c0 k0 I)|apply(Old b0 n0 c0 k0 I)])BoundX)
as(top&next&PtrNew&New&Apart).
destruct(YgIK input ctxt s0 k sys head m y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower value ws cache kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge
(eq_trans Eq Nw) (Nib nib Nw)Sites Read End Cb
(ex_intro _ top(ex_intro _ next(conj PtrNew(conj New ltac:(intros b0 n0 c0 k0 I;exact(Apart b0 n0 c0 k0(or_intror I))))))))as(row&Ct&GapOut).
pose proof(proj1 Ct)as(hr&_&_&_&_&_& (_&A) &_&_&R1).
pose proof New as(_& (_&B) &_&_&R2).
rewrite A in B;injection B as Same.
assert(row=next)by(rewrite<-(Yedu y hr row R1),<-(Yedu y top next R2),Same;reflexivity).
subst row;exists next;split;[exact Ct|split;[exact GapOut|]].
intros b0 n0 c0 k0 I;exact(Apart b0 n0 c0 k0(or_introl I)).
Qed.
End QbU1.

Module QbU2.
Import QcB QdE Qb9C Qas Qb0K.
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
Import Qjg QvS QbU1 QbNA QbSp Qar QY QT QU Qan QrP Qap QaC QdH QQ Qa8 QsN Qai Q2b Qao QJ Qcd Qaa QN Qa2 QG Qaz Qby Qad Qd0 Qae QeI Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgKE input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yav(YIS pl)cache ->
(w2n target+20<=w2n bs \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h Yco m ->Ya m(strlit "addr")target ->
YbF m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(Yco,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
YgIH m ws) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(YbW x bs tx ->YbW t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya3 x ev rec ->Ya3 t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Reader Gh Rh At Here En Run Time.
refine(YgKD input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep hp HpPtr X SepX Bounds.
pose proof(proj1 Cb)as(q&Hq&_&_&_&Ready).
unfold Yo in Hq;rewrite HpPtr in Hq;injection Hq as<-.
exact(YgII input ctxt s0 k sys m y lower hp ws cache X value D Sys
(Yn _ _ _ _ _ _ Hit Site)U P Work HpPtr Ready
(Reader m y value Site Addr Cb Gb Rb Read End Keep)SepX Bounds Read End).
Qed.
End QbU2.

Module QbU3.
Import QcB QdE Qas Qb9C.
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
Import Qjg QvS QbU1 QbNA QbSp Qar QY QT QU Qan QrP Qap QaC QdH QQ Qa8 QsN Qai Q2b Qao QJ Qcd Qaa QN Qa2 QG Qaz Qby Qad Qd0 Qae QbU2 QbSu QaWv QeI Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgKF input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yav(YIS pl)cache ->
(w2n target+20<=w2n bs \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h Yco m ->Ya m(strlit "addr")target ->
YbF m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(Yco,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
exists beg last,88<=beg/\YsR m ws bs beg last) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(YbW x bs tx ->YbW t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya3 x ev rec ->Ya3 t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Reader Gh Rh At Here En Run Time.
refine(YgKE input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep.
destruct(Reader m y value Site Addr Cb Gb Rb Read End Keep)as(beg&last&L&Forest).
exact(YgIQ input ctxt s0 k sys m lower ws bs beg last D Sys
(Yn _ _ _ _ _ _ Hit Site)U P Work(N.le_trans _ _ _ End(evaluate_clock _ _ _ _ Read))L Forest).
Qed.
End QbU3.

Module QbU4.
Import QcB QdE Qas Qb9C.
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
Import Qjg QvS QbU1 QbNA QbSp Qar QY QT QU Qan QrP Qap QaC QdH QQ Qa8 QsN Qai Q2b Qao QJ Qcd Qaa QN Qa2 QG Qaz Qby Qad Qd0 Qae QbU2 QbSu QaWv QbU3 QaWu QeI Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgKG input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yav(YIS pl)cache ->
(w2n target+20<=w2n bs \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->
w2n pl<=w2n ws ->
(exists beg last,88<=beg/\YsR h ws bs beg last) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(YbW x bs tx ->YbW t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya3 x ev rec ->Ya3 t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Below(beg&last&L&Forest)Gh Rh At Here En Run Time.
refine(YgKF input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep.
exists beg,last;split;[exact L|].
destruct Forest as(_&_&Witness&Upper).
pose proof Rb as(_& (_&_&_&_&_& (hp&old&fresh&warm&PtrM&_&Lim&BT&TF&FM&MF&FH&Bs&_) &_) &_).
split;[exact Bs|split;[exists hp;split;[exact PtrM|lia]|split;[|exact Upper]]].
destruct(proj1 Cache)as(_&_&_&_&_&Ws&_).
destruct(proj1 Cb)as(_&_&_&_&_&WsM&_).
apply(Ycpc h m ws bs beg last Witness(eq_trans WsM(eq_sym Ws))).
intros ptr Lo Hi;apply Keep;lia.
Qed.
End QbU4.

Module QbU5.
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
Import Qa8 Qbc Qaiw QeI QaI QN Qaz Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Lemma YgKH {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first(kb:word 64):
Yam x bs pl rows n bo arr tx log builder msg fence first ->
YbW x bs tx ->w2n kb+32<=w2n bs ->Yaj bs tx ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
((forall a,w2n a+8<=w2n Yz ->memory z a=memory x a) \/
YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52) ->
YbW z bs tx.
Proof.
intros R I Lo Order G D B W.
destruct W as[Heap|[Early|Key]].
- pose proof R as(hp&_&_&_&H&_&Fit&_).
refine(YddS x z bs pl rows n bo arr tx log builder msg fence first hp hp R I H _(N.le_refl _)D B _).
+unfold Yo;now rewrite G.
+intros;apply Heap;lia.
- pose proof R as(hp&_&_&_&H&_&Fit&_).
refine(YddS x z bs pl rows n bo arr tx log builder msg fence first hp hp R I H _(N.le_refl _)D B _).
+unfold Yo;now rewrite G.
+intros;apply Early;right;lia.
- exact(YddR x z bs pl rows n bo arr tx log builder msg fence first R I(proj1 Order)(proj2 Order)G D B Key).
Qed.
End QbU5.

Module QbU6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbg QOu QT Qa3 QZ Qap QaK QaG QbU QoL Qbq QpP QQ Qab Qag QJ QdP QhT Qaa QN Qa2.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Definition YMN p:=Ysu p||
match p with Store a e=>Yvn[96]a e|_=>false end.
Definition YgKI f:=arithmetic_reader 8 f||
Ydr(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f||
Ydr(List.map strlit["u256_to_be32";"is_warm_storage_key";"warm_storage_key";
"get_storage_original";"get_storage";"set_storage"])f.
Lemma YgKJ:YeR YMN YgKI opcode=true.
Proof. vm_compute;reflexivity. Qed.


Lemma YgKK {F}(h x z:state 64 F)ev q r:
code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->
YMN q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaW r ->Yle x z.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylx(fun _=>false)q=true).
{ destruct q;cbn[Ysu]in Check;try discriminate Check;
cbn[Qag.Ylx Qac.Ylx];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf5 _ NoCalls q Read x z r(Yc2 _ _ _ _ C At)Run)as Eq.
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with Yvn _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
refine(conj(proj2(Ybj _ _ _ _ Run))(conj D(conj B _))).
intros addr End;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));intro Eq;subst addr.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
rewrite Yq in End by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbU6.

Module QbU7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QOu QT Qa3 QAT Qap QbU Qh3 QaU QT3 QQ Qhz Q3O QJ QN QEo.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma Y36 {F}(x z:state 64 F)ev f args p ls rt r:
mapped x ->YH ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
Ydr(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->Yle x z.
Proof.
intros M Fr Ev Name En Run Good.
pose proof(proj1 M)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Far:forall addr,w2n addr+8<=scratchStart ->forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w).
{ intros a Low i[<-|[<-|[<-|[]]]];apply Yp5;try exact Fr;lia. }
apply Ymc in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QAT.YeXf)as ->.
refine(conj _(conj D(conj B(Ye2U(set_locals ls(dec_clock x))z ev r M Fr Ev Run Good)))).
apply fmap_eq_flookup;intro k;exact(YbG k _(Ybx k 4)(Yh guestFn_stack_pop)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z r C Run).
- refine(conj _(conj D(conj B(Ye2V x z(strlit "charge_gas")args p ls rt ev r eq_refl M Ev Fr En Run)))).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QAT.charge_lookup)as ->.
apply fmap_eq_flookup;intro k;exact(YbG k _(Ybx k 4)(Yh guestFn_charge_gas)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z r C Run).
- refine(conj _(conj D(conj B(Ye2V x z(strlit "pc_add")args p ls rt ev r eq_refl M Ev Fr En Run)))).
destruct En as(vs&_&Lk&_);rewrite C in Lk.
apply fmap_eq_flookup;intro k;exact(Ybx k 4(strlit "pc_add")ltac:(vm_compute;reflexivity)vs p ls rt Lk(set_locals ls(dec_clock x))z r C Run).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YfZT)as ->.
refine(conj(YfZV(set_locals ls(dec_clock x))z r C Run)(conj D(conj B _))).
destruct credit_writes_checked as(A&G&W).
intros a Low;exact(YGl(set_locals ls(dec_clock x))z ev _ _ r C Ev A G W credit_cw Run a(Far a Low)).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QT3.charge_lookup)as ->.
refine(conj(YfZU(set_locals ls(dec_clock x))z r C Run)(conj D(conj B _))).
destruct state_charge_writes_checked as(A&G&W).
intros a Low;exact(YGl(set_locals ls(dec_clock x))z ev _ _ r C Ev A G W charge_cw Run a(Far a Low)).
Qed.
End QbU7.

Module QbU8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbg QOu QbU6 QbU7 Qiz QT Qah Qce Qap QbU QaU Qbq QAA QpP QQ QbT Qe8 Qab QdW Qag Qao QJ QhT Qaa QN Qa2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma YDh:keeps_key(strlit "ev")YmA opcode=true.
Proof. vm_compute;reflexivity. Qed.

Definition YVk:=List.map strlit["u256_to_be32";"is_warm_storage_key";"warm_storage_key";
"get_storage_original";"get_storage";"set_storage"].
Lemma YgKL:List.forallb YeH YVk=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgKM {F}(h t:state 64 F)ev(P:state 64 F->Prop)r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
(forall x y,mapped x ->Yle x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f YVk ->
lreach opcode h site x ->YN site f args ->P x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->P t.
Proof.
intros M Ev Fr Move Write Init Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDh L))Ev). }
refine(YEc opcode h P YMN YgKI M _ _ _ YgKJ r t Init Run _).
- intros x y Mx Eq D B;apply(Move x y Mx).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ L))
(YgKK h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgKI in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbQ 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+exact(Move x z Mx(Y36 x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)Px).
+apply Ymc in W.
pose proof((proj1(List.forallb_forall _ _))YgKL f W)as Quiet.
destruct(YcF _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End QbU8.

Module QbU9.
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
Import QbU5 Qjg QbMb QvS Qqp QbN0 QbTk QbTn QbU8 QbTo QbTr QDI Qar QT Qce QrP Qap QaC QAA QdH QQ Qa8 Qab Qao QeI Qac QN Qa2 Qaz Qby Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgKN {FF}(head h:state 64 FF)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache site0 x0 args0:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
G h ->R h items ->YbW h bs tx ->
lreach opcode h site0 x0 ->YN site0(strlit "get_storage_original")args0 ->G x0/\R x0 items/\YbW x0 bs tx.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih At0 Here0.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u/\R u items/\YbW u bs tx).

assert(Frame:forall x y,Yl y=Yl x ->Inv x ->Inv y).
{ intros x y Eq(Gx&Rx&Ix).
exact(conj(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(YdM x y bs tx Eq Ix))).
}
apply(Frame(Yl x0)x0 eq_refl).
refine(proj1(YgJr h x0 Inv site0 args0(proj1 M)
(Frame h(Yl h)eq_refl(conj Gh(conj Rh Ih)))_ At0 Here0)).
intros site x f args p ls rt At Here Split En z v Body Pre.
apply(Frame z(Yl z)eq_refl).
destruct(Frame(Yl x)x eq_refl Pre)as(Gx&Rx&Ix).
unfold Y3o in Split;apply orb_true_iff in Split.
assert(Keep:(G z/\ R z items) /\(YbW x bs tx ->YbW z bs tx) ->Inv z)
by(intros((A&B) &F);exact(conj A(conj B(F Ix)))).
destruct Split as[Allowed|Warm].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDh At))Ev)as Ex.
destruct(YIC h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YfyG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|]].
refine(YgKH x z bs pl rows n bo arr tx log builder msg fence first kb
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia)Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia. }
+apply bool_decide_spec in Warm;subst f;apply Keep;destruct(proj2(YgK1 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&_);exact(conj Post Iwarm).
Qed.
End QbU9.

Module QbUA.
Import Qb83.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Q6O QbMe QvS Qar QY QbG QrX QZ QaC QgO QQ QmF Qbs QN Qaq Qy6 Qad Qee Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgKO {F}(head s en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top nj:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
globals en=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->
memaddrs en=memaddrs s ->be en=be s ->YQA s en hp top log ->
G en.
Proof.
intros G M(P& (Warm0&Fields) &Old)H Al Span PL Before After Bo Arr FloorLo Ge De Be Jf.
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(IdxLo:w2n log+YJ<=w2n arr+128)by lia.
pose proof(proj1 P)as(h&_&_&_&Ptr&_&_&_&TxEnd&FM&MF&FH&_).
pose proof(Yc0 s hp h H Ptr)as Eq;subst h.
assert(Own:owns log YJ)by(left;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity).
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(Yfxd s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top
M P H Hen Al Span Before After IdxLo FloorLo Own _ _ _ _ De Be(fun a Bound=>Jf a(or_introl Bound))).
+apply Keys;discriminate.
+apply Keys;discriminate.
+apply Keys;discriminate.
+intros[];apply Keys;discriminate.
- pose proof(w2n_lt hp);pose proof(w2n_lt arr).
split.
+split.
*apply(Yrj s en msg ltac:(lia));[|exact Warm0].
intros x A;apply Jf;unfold YB in*;lia.
*apply(YhD s en tx Fields).
intros q J;pose proof(Yf1d q J);unfold Yj;apply Jf;rewrite Yq by lia;lia.
+intros x E.
refine(eq_trans _(Old x E)).
apply Jf;[left;exact(Yf29 head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 P)H x E)|].
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
End QbUA.

Module QbUB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbUA QvS Qqp Qb8Q QVS QY QT QU QrX QZ QaC QQ Qab QJ Qte QiH QajC QN Qaq Qas QzD QaQ Qad Qdz QeP Qcp QazX Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgKP {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp outer key value ret:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Yo s hp ->YaP s hp outer ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n log+YJ<=w2n(Yx outer) ->w2n key<=w2n log ->
Yj s tx 32=Word(Yx outer) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M P H Row PL Before After Bo Arr FloorLo Far Early Slot J Cap T K V Run.
pose proof(proj1(proj1 P))as(h&_&_&_&Ptr&_&Lim&_&TxEnd&FM&MF&FH&_).
pose proof(Yc0 s hp h H Ptr)as Eq;subst h.
pose proof(w2n_lt hp)as Dim.
destruct(YecO _ s s t hp log outer key value ret Row M H Lim ltac:(lia)J Cap T K V(reached_root _ _)Run)
as(en&fin&rv&count&At&Ev&Fr&_&Te&Ke&Ve&Al&Span&_&Ge&De&Be&Jf).
set(top:=Yab hp(n2w(Yau outer)))in*.
pose proof(YgKO head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top _
M P H Al Span PL Before After Bo Arr FloorLo Ge De Be Jf)as Pen.
assert(Se:Yj en tx 32=Word(Yx outer)).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by lia;lia|rewrite Yq by lia;lia]. }
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:YaP en top outer).
{ apply(YWL en hp top outer);[|exact(proj1 Span)].
apply(Yep s en hp outer Row De Be).
intros b len a Seg C.
pose proof(YiI s hp outer b len Row Seg).
pose proof(YIx s hp log outer Row Far log YJ b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YB,YU in*;lia. }
assert(Q:Yf2m en(Yx outer)key).
{ exists top,outer;split;[exact Hen|split;[reflexivity|split;[exact R|]]].
destruct R as((_&Width&_&_&_&_&_&End&pos&z&ls&free&Lay&_) &_).
assert(Small:Yau outer<=60)by(unfold Yky in Width;intuition lia).
change YJ with 16777216 in Far.
eapply YdCn;[exact Lay|exact End|exact Al|left;lia]. }
apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Fr).
exact(Yf3B head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
(Build_record_table 32 20 24 8)(Yx outer)key value rv(path_mapped _ _ _ _ M At)Pen
ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)Se Q Te Ke Ve Ev).
Qed.
End QbUB.

Module QbUC.
Import Qb84 Qb83 Qb82 Qan.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QaA Q6O QbMe QbUB QvS Qqp Qar QY QT Qah QU QbG QKv QZ QaC Qw2 QfV QQ QJG QFk Qbs Qac Qbo QPP QIw QN Qaq Qas QC6 Qad QeP Qcp.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).


Import extra.
Lemma YgKQ:forallb(fun key=>forallb(entry_ok key YRG)(functions guestAst) &&keeps_key key YRG(Yh guestFn_htab_new))[strlit "bal_accounts";strlit "bal_idx_stor";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgKR {F}(s t:state 64 F)name k:List.In k[strlit "bal_accounts";strlit "bal_idx_stor";strlit "bal_idx_accts"] ->mapped s ->
evaluate(YeIZ name,s)=(None,t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I M Run.
destruct(Yc1 s t(Some name)_ _ Run)as(body&ls&sh&ret&u& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)YgKQ k I)as Check;apply andb_true_iff in Check as[Closed Checked].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exact(Yap _ _ Closed(_,en)(proj1 M)Checked _ _ Body).
Qed.

Theorem YgKS {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp target kb registry key:
let P:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->P s ->YmG s tx hp log kb target registry ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n key<=w2n log ->Ya s(strlit "outer")(Yx target) ->Ya s(strlit "addr")key ->
evaluate(Ypo,s)=(None,t) ->P t.
Proof.
intros P M(Pair&Orders) (_& (_&Slot) &Base&Al&H&Fit&J&Cap& (Tr&Far&_) &_)PL Before After Bo Arr FloorLo Early T K Run.
unfold Ypo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeIn,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeIa s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeKd mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(YQ _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YQ _ _ _ _ Alloc M)).
assert(He:Yo en h)by(change(Yo(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Re:YaP en h target).
{ apply(YqI en hp h target);[apply(Yep s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YBL s hp target b len Tr Seg);unfold YB in W;lia. }
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Pen:P en).
{ split.
- refine(Yfxd s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp h
M Pair H He A ltac:(lia)Before After ltac:(lia)FloorLo _ _ _ _ _ Dom Byte(fun a Bound _=>Old a Bound)).
+left;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity.
+rewrite Gl;apply(YeZ4 s mid(strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+rewrite Gl;apply(YeZ4 s mid(strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+rewrite Gl;apply(YgKR s mid(strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+intros[];rewrite Gl;apply(YgKR s mid(strlit "inner"));[cbn;tauto|exact M|exact Alloc|cbn;tauto|exact M|exact Alloc].
- exact(Yf2B head s en bs pl rows n bo arr tx log buf msg fence first packet stop hp H Old(proj1 Pair)Orders). }
pose proof(proj1 Pair)as(u&_&_&_&Pu&_&_&_&TxEnd&FM&MF&FH&_).
pose proof(eq_trans(eq_sym H)Pu)as Eq;injection Eq as<-.
apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
refine(YgKP head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h target key hp rv
Me Pen He Re PL Before After Bo Arr FloorLo Far Early _ _ _ Tab Key Val Ev).
- unfold Yj;rewrite Old;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- rewrite Gl,G by(cbn;tauto);exact J.
- rewrite Gl,G by(cbn;tauto);exact Cap.
Qed.
End QbUC.

Module QbUD.
Import Qb84 Qb83 Qb82 Qan.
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
Import QaA Qit Qb8H QvS QbR Qar QY QT Qa3 QU QbG QsF QZ Qbu Qd5 QQ Qih QmF Qb8K QaI QN Qaq Qyw Qas Qnw Qb8L Qy6 QfP Qee.
Open Scope N_scope.
Local Opaque Yi evaluate.


Theorem YgKT {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm r key value ret:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Ybe s hp r ->
Yav(YF5(YS bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))r ->
w2n msg+176<=w2n(Yx r) ->
Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G M(Inv& (Warm0&Fields) &Old)Layen Rs Apart Above T K V Run.
pose proof Layen as(Hen&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bounds).
destruct(YoS s t hp ret M Hen Al Lim Run)as(Names&top&Ht&Alt&Span).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;destruct(N.le_gt_cases 88(w2n a))as[L0|L0].
- apply(Yf2y s t hp r key value ret(n2w 88)(w2n msg+176-88)a Rs Hen Lim M T K V Run);
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
- assert(Bad:~memaddrs s a)by(rewrite(proj2 M);intros Inside;pose proof(proj1(YB5 a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia).
exact(Yf33 s t _ _ a(proj1 M)Bad(Yaws _ _ _ _ setter_decl)Run). }
assert(LK:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(YGT s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(YeZ0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b&len&Reg&Lb&Ln&Eb&Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(Yfg _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbG k _(Ybx k 10)(Yh guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
- refine(Yf2u s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm
M Inv Layen Ht Alt Span _ _ _ _ D B _ LK).
+apply Keys;now left.
+apply Keys;right;now left.
+apply Keys;cbn;tauto.
+intros flag;apply Keys;destruct flag;cbn;tauto.
+intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yrj s t msg ltac:(lia));[intros a C;apply Early;unfold YB in C;lia|exact Warm0].
*apply(YhD s t tx Fields).
intros q J;pose proof(Yf1d q J);unfold Yj;apply Early;rewrite Yq by lia;lia.
+intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(Yf28 head bs pl rows n log bo arr builder tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
rewrite<-(Old x E);apply(YGT s t hp r key value ret x Rs Hen Lim M T K V Run).
assert(O:YS bs pl rows n bo arr tx log builder fence first b len)by(left;left;exact Rg).
destruct(Bounds b len O)as(Lb&Ln&Eb).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(Yfg _ r)Apart b len(or_introl O))Within)))).
Qed.
End QbUD.

Module QbUE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbUD QbUA QvS Qqp Qar QT QU QsF QaC Qd5 QQ Qab Qbs QJ QiH QajC Qbj QN Qaq Qas QzD Qad QeP Qcp QazX Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgKU {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp old fresh warm inner key value ret:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Yo s hp ->YaP s hp inner ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n msg+176<=w2n(Yx inner) ->
Ygl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->
Yav(YF5(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))inner ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")(Yx inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M P H Row PL Before After Bo Arr FloorLo Above Layout Apart J Cap T K V Run.
pose proof Layout as(_&_&Lim&_&TxEnd&FM&MF&FH&_&_&_&_&_&Gr&_).
assert(Far:w2n log+YJ<=w2n(Yx inner))by lia.
pose proof(w2n_lt hp)as Dim.
destruct(YecO _ s s t hp log inner key value ret Row M H Lim ltac:(lia)J Cap T K V(reached_root _ _)Run)
as(en&fin&rv&count&At&Ev&Fr&_&Te&Ke&Ve&Al&Span&_&Ge&De&Be&Jf).
set(top:=Yab hp(n2w(Yau inner)))in*.
pose proof(YgKO head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top _
M P H Al Span PL Before After Bo Arr FloorLo Ge De Be Jf)as Pen.
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:YaP en top inner).
{ apply(YWL en hp top inner);[|exact(proj1 Span)].
apply(Yep s en hp inner Row De Be).
intros b len a Seg C.
pose proof(YiI s hp inner b len Row Seg).
pose proof(YIx s hp log inner Row Far log YJ b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YB,YU in*;lia. }
assert(L:Ygl en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first top old fresh warm).
{ refine(YqN s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp top old fresh warm
Layout Hen Al Span _ _ De Be _).
- rewrite Ge,!FLOOKUP_UPDATE;reflexivity.
- rewrite Ge,!FLOOKUP_UPDATE;reflexivity.
- intros a[C|[C|[C|(r&b&len&I&Seg&C)]]];try(apply Jf;unfold YB in C;lia).
destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Sep).
destruct(YcA s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
assert(Own:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YJ)
by(left;left;unfold Ybq;right;right;right;left;right;split;reflexivity).
specialize(Sep log YJ b len Own Seg);apply Jf;unfold YB,YU in*;lia. }
apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Fr).
exact(YgKT head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
top old fresh warm inner key value rv(path_mapped _ _ _ _ M At)Pen L(proj1 R)Apart Above Te Ke Ve Ev).
Qed.
End QbUE.

Module QbUF.
Import Qb84 Qb83 Qb82 Qan.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Q6O QbUE Qb8H QvS Qqp Qar QU QsF QaC Qd5 QQ QPP QIw QN Qaq Qas Qazk QGV Qad QeP Qcp Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgKV {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp old fresh warm target key ret:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Yo s hp ->YaP s hp target ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n msg+176<=w2n(Yx target) ->
Ygl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->
Yav(YF5(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))target ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "inner")(Yx target) ->Ya s(strlit "key")key ->
evaluate(YHt,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M P H Tr PL Before After Bo Arr FloorLo Above Layout Apart J Cap T K Run.
pose proof Layout as(_&_&Fit&_&TxEnd&FM&MF&FH&_).
destruct(Yecd s t hp target key ret M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yab hp(n2w 32))in*.
assert(He:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Re:YaP en h target).
{ apply(YqI en hp h target);[apply(Yep s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YBL s hp target b len Tr Seg);unfold YB in W;lia. }
assert(A:aligned 3 h)by(unfold h,Yab;apply aligned_align).
assert(Keep:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory en a=memory s a).
{ intros a Cell;apply Old;pose proof(Ys0 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Layout a Cell);lia. }
assert(Le:Ygl en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first h old fresh warm).
{ refine(YqN s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp h old fresh warm
Layout He A ltac:(lia)_ _ Dom Byte Keep);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Pe:G en).
{ split.
- refine(Yf2u s en bs pl rows n bo arr tx log buf cell dir msg fence first floor _
hp h old fresh warm M(proj1 P)Layout He A ltac:(lia)_ _ _ _ Dom Byte _ Keep).
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros[];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Old;lia.
- exact(Yf2B head s en bs pl rows n bo arr tx log buf msg fence first packet stop hp H
(fun a Bound=>Old a ltac:(lia)) (proj1(proj1 P)) (proj2 P)). }
apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YgKU head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h old fresh warm target key hp rv Me Pe He Re PL Before After Bo Arr FloorLo Above Le Apart Je C Tab Key Val Ev).
Qed.
End QbUF.

Module QbUG.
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
Import QaA QaB QbTK QbTJ QvS Qqp QbTZ QbTY QbTU QbUC QbUF QeE Qar Qah QU QAZ QK4 QMz QrP Qa9 QaC Qd5 QQ QbL Qb9 Qbj QaI QaR QN Qas QD0 QC6 Qad Qcp.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Import panProps.
Import Parameters.
Local Lemma decided_refl(a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.

Theorem YgKW {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
YFE s tx prior log kb address lo items hp outer registry count ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n msg+176<=lo ->w2n target<=w2n log ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G M Gs(prev& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&Targets&Ptr&Keys&Inner&PF&Cover&Choice)PL BLog After Bo Arr FloorLo Above Low Addr K Table Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
pose proof(YgJT s tx hp log kb outer registry target Live Low)as Q.
set(rest:=YSd outer active).
assert(Group:YcY s hp owns(outer::(items++rest))).
{ apply(YwK s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrK _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yx outer<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrK _ _ _)I0)))]. }
destruct(YaD Yz2 _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold Yz2 in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Ypo,s)=(None,u))in Sel.
destruct(YgJ6 s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log Sel)
as(h&row&src&PtrU&A&Grow&Id&Width&New&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y46 k ->keeps_key k Ydj Ypo=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Closed)Checked;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
pose proof(YgKS head s u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp outer kb registry target
M Gs Live PL BLog After Bo Arr FloorLo Low Table Addr Sel)as GuState.
assert(Ex:Yue u bs pl rows n bo arr tx log builder msg fence first(src::items)).
{ refine(YgJ7 s u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm h(src::items)(row::rest)
Lay BLog After PtrU Keep _ _ _).
+apply(YwK u h owns(src::row::(items++rest)));[|exact Gu].
intros q[<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+intros q Iq;destruct(bool_decide(Yx q=Yx outer))eqn:E.
*apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
*exists q;split;[right;apply YrK;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+intros q m[<-|Iq]Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _(or_intror Im))))as(B&_&Wide&Rep).
pose proof(YcA s hp _ _ _ _ Rep B Wide(Yx m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in*;lia.
}
destruct(Yp3 u bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 GuState)))as(h' &os&fs&ws&Lu).
pose proof(proj1 Lu)as Hu;pose proof(eq_trans(eq_sym PtrU)Hu)as Eq;injection Eq as<-.
pose proof(proj2(YCA u bs pl rows n bo arr tx log builder msg fence first _ src Ex(or_introl eq_refl)h os fs ws Lu))as Sep.
pose proof Lay as(_&_&_&_&_&_&End&Bound&_).
exact(YgKV head u t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h os fs ws src kb ret
(YQ _ _ _ _ Sel M)GuState PtrU Ready PL BLog After Bo Arr FloorLo ltac:(rewrite New;lia)Lu Sep
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail).
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya7 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
destruct(YaD Yz2 _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold Yz2 in Sel;rewrite evaluate_eqn in Sel;cbn[YDk evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcX _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yx r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yx r))s)in*.
assert(T:Ya u(strlit "inner")(Yx r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
pose proof(proj2(YCA s bs pl rows n bo arr tx log builder msg fence first items r Ext Iq hp old fresh warm Lay))as Sep.
pose proof(PF(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as Bound.
pose proof(YqN s u bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay H Al
(conj(N.le_refl _)Fit)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Lu.
exact(YgKV head u t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp old fresh warm r kb ret
M(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s u eq_refl Gs)
H(Yh3 s u hp r eq_refl Tr)PL BLog After Bo Arr FloorLo ltac:(lia)Lu Sep J Cap T Ku Tail).
Qed.
End QbUG.

Module QbUH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import QbTP QY QT QU QLH QZ QaC QHU Qawl Qawm QkU QQ Qab QJ Qac QGp Qb05 Qawr QPP QN Qaq Qas Qib QzD Qad Qcp Qazm QazX Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).

Definition YgKX {F}(s:state 64 F)hp tx target:=
forall off peer,List.In off[16;48;64] ->Yj s tx off=Word(Yx peer) ->
YaP s hp peer ->Yav(YZ peer)target.

Theorem YgKY {F}(s t:state 64 F)hp tx log n target key val ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n(Yx target) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
YaP s hp target ->YLR s hp target key ->
Ya s(strlit "t")(Yx target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
YtQ s tx log ->YgKX s hp tx target ->
evaluate(js,s)=(Some(panSem.Return ret),t) ->YtQ t tx log/\
(forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
Proof.
intros M H Al Fit Low After Before J Cap Count Tr Q T K V Owners Sep Run.
pose proof(YBL s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_&_&End).
assert(Bound:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YIx s hp log target Tr ltac:(lia))as Away.
pose proof(YgJG s log hp target M H Fit J Cap Tr T ltac:(lia))as U.
destruct(YedB s t hp log n _ ret M H Fit Bound J Cap Count T Run)as(Nt&Room).
destruct(YecO js s s t hp log target key val ret Tr M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en&fin&rv&j&At&SetRun&Exit&_&_&_&_&_&Span&_&Names&_).
set(next:=Yab hp(n2w(Yau target)))in*.
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(YGk(w2n next)en fin _(path_mapped _ _ _ _ M At)
ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
assert(Ht:Yo t top)by(change(Yo(Yl t)top);rewrite Exit;exact Pt).
destruct(YeKk s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)
as(_top&_row&_&_&_&_&_&_&_&Keep).
assert(Tx:Yav(fun b len=>b=tx/\ len=72)target).
{ pose proof Tr as((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_).
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
intros b len c k[-> ->]Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia. }
destruct(YeKl s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)
as(stop&row&Ps&_&_&_&_&_&Peers).
unfold Yo in Ps;rewrite Ht in Ps;injection Ps as<-.
assert(TxKeep:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Size;unfold Yj;rewrite(Keep tx 72);[reflexivity|lia|lia|lia|right;exact After|exact Tx|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact TxKeep].
intros endhp last Hp C off I.
unfold Yo in Hp;rewrite Ht in Hp;injection Hp as<-.
rewrite Nt in C;injection C as<-.
destruct(Owners hp n H Count off I)as(peer&Slot&Ready&Gap&Hist).
exists peer;split.
- rewrite TxKeep;[exact Slot|cbn in I;intuition lia].
- split;[exact(proj1(Peers peer Ready Gap(Sep off peer I Slot Ready)))|split;[exact Gap|]].
pose proof(Yecf js s s t hp log n ret target peer Tr M H Fit ltac:(lia)
J Cap Count T Ready Al Hist Low U M(reached_root _ _)Run)as Keys.
assert(Inc:w2n(n+n2w 1)%w=w2n n+1).
{ apply Yq;change(dimword 64)with 18446744073709551616;unfold YbE in Room;lia. }
rewrite Inc;apply(YKZ t t log(w2n n+1)(w2n n+1)next top peer peer(N.le_refl _)eq_refl);
[reflexivity|intros k Reg;exact(Y7p next peer k top Reg More)|exact Keys].
Qed.
End QbUH.

Module QbUI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import QbUH QY QT QU QcN QML QLH QZ QaC Qth QkU QQ Qac Qb9 QGp Qawr QPP QIw QN Qaq Qas Qad QeP Qcp Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).

Theorem YgKZ {F}(s en fin t:state 64 F)hp top tx log n target key val ret:
Yo s hp ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n(Yx target) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=YbE ->
YaP s hp target ->YLR s hp target key ->
YtQ s tx log ->YgKX s hp tx target ->
mapped en ->Yo en top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals en)journal_key=Some(ValWord n) ->
memaddrs en=memaddrs s ->be en=be s ->(forall a,w2n a+8<=w2n hp ->memory en a=memory s a) ->
Ya en(strlit "t")(Yx target) ->Ya en(strlit "key")key ->Ya en(strlit "value")val ->
evaluate(js,en)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->YtQ t tx log/\
(forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
Proof.
intros H Low After Before Count Room Tr Q Owners Sep M P A Grow J Cap N D B Old T K V Run Exit.
assert(Row:forall r,YaP s hp r ->YaP en top r).
{ intros r R;apply(YqI en hp top r);[apply(Yep s en hp r R D B)|lia].
intros b len x Seg W;apply Old;pose proof(YBL s hp r b len R Seg);unfold YB in W;lia. }
pose proof(YBL s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_&_&End).
assert(Tx:forall o,o+8<=72 ->Yj en tx o=Yj s tx o).
{ intros o Bound;unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(O:YtQ en tx log).
{ apply(YeZi s en tx log hp n top n H Count(N.le_refl _)Owners P(proj1 Grow)N D B).
- intros off r I Slot R b len x Seg W;apply Old;pose proof(YBL s hp r b len R Seg);unfold YB in W;lia.
- exact Tx.
- intros i o Lt Off;unfold Yj;apply Old.
destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
destruct Off;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(S:YgKX en top tx target).
{ intros off peer I Slot R.
destruct(Owners hp n H Count off I)as(q&OldSlot&Ready&_).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
rewrite<-(Ya7 en top top q peer(proj1(Row q Ready))(proj1 R)Eq).
exact(Sep off q I OldSlot Ready). }
assert(Qe:YLR en top target key).
{ destruct Q as[Z|(Alloc&Fit&Apart)].
- left;unfold Yd6,Yj;rewrite Old;[exact Z|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- right;split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
destruct(YgKY en fin top tx log n target key val ret M P A(proj2 Grow)Low After Before J Cap N(Row target Tr)Qe T K V O S Run)as(Done&Keep).
split.
2:{ intros o Size;change(Yj(Yl t)tx o=Yj s tx o);rewrite Exit;exact(eq_trans(Keep o Size)(Tx o Size)). }
intros endhp last Hp C off I.
assert(Pf:Yo fin endhp)by(change(Yo(Yl fin)endhp);rewrite<-Exit;exact Hp).
assert(Cf:FLOOKUP(globals fin)journal_key=Some(ValWord last))by(rewrite<-(f_equal(@globals 64 F)Exit:globals t=globals fin);exact C).
destruct(Done endhp last Pf Cf off I)as(r&Slot&R&Gap&Hist).
exists r;split;[change(Yj(Yl t)tx off=Word(Yx r));rewrite Exit;exact Slot|].
split;[exact(Yh3 fin t endhp r Exit R)|].
split;[exact Gap|change(YkS(Yl t)log(w2n last)endhp r);rewrite Exit;exact Hist].
Qed.
End QbUI.

Module QbUJ.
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
Import panProps.
Import QaB QbUH QbTV QbUI QeE QT Qah QU QLH Qa9 QaC Qw2 QkU QQ Qb9 Qb05 Qawr QPP QaI QN Qas QzD QD0 QazV Qazg QC6 Qazk QGV Qad Qcp Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).




Lemma YgKa {F}(s t:state 64 F)hp tx log n target key ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n(Yx target) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
YaP s hp target ->YLR s hp target key ->
Ya s(strlit "inner")(Yx target) ->Ya s(strlit "key")key ->
YtQ s tx log ->YgKX s hp tx target ->
evaluate(YHt,s)=(Some(panSem.Return ret),t) ->YtQ t tx log.
Proof.
intros M H Fit Low After Before J Cap Count Tr Q T K Owners Sep Run.
destruct(Yecd s t hp target key ret M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yab hp(n2w 32))in*.
assert(He:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)journal_key=Some(ValWord n))by(unfold journal_key;rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(A:aligned 3 h)by(unfold h,Yab;apply aligned_align).
destruct(YedB en fin h log n _ rv Me He(proj2 Span)ltac:(pose proof(w2n_lt tx);lia)Je C N Tab Ev)as(_&Room).
exact(proj1(YgKZ s en fin t hp h tx log n target key hp rv H Low After Before Count ltac:(lia)
Tr Q Owners Sep Me He A ltac:(lia)Je C N Dom Byte ltac:(intros a W;apply Old;lia)Tab Key Val Ev Exit)).
Qed.

Theorem YgKb {F}(s t:state 64 F)tx hp log buf r prior addr key n ret:
mapped s ->YmG s tx hp log buf r prior ->
88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n(Yx r) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
YtQ s tx log ->YgKX s hp tx r ->
Ya s(strlit "outer")(Yx r) ->Ya s(strlit "addr")addr ->
YLR s hp r addr ->Ya s(strlit "key")key ->
eval s YDk=Some(ValWord(n2w 1)) ->
evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->
YtQ t tx log.
Proof.
intros M Dir Low After Before Count Owners Sep T K Query KV Guard Run.
destruct(YaD Yz2 _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold Yz2 in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Ypo,s)=(None,u))in Sel.
destruct(YgJQ s u tx hp log buf r prior addr M Dir T K Sel)as(Updates&Loc).
destruct(YecL s u tx hp log buf r prior n addr M Dir Count Low T K Updates Sel)
as(en&fin&h&rv&Me&_&Ev&Exit&He&Ae&Span&Je&Ce&CountE&Room&Tab&Key&Val&_&Dom&Byte&Old).
destruct Dir as(_&_&Base&Al&H&Fit&J&Cap& (R&L&_) &O).
destruct(YgKZ s en fin u hp h tx log n r addr hp rv H Low After Before Count ltac:(lia)
R Query Owners Sep Me He Ae ltac:(lia)Je Ce CountE Dom Byte Old Tab Key Val Ev Exit)as(Ou&Tx).
destruct(YedB en fin h log n _ rv Me He(proj2 Span)ltac:(pose proof(w2n_lt tx);lia)Je Ce CountE Tab Ev)as(Cf&_).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(n+n2w 1)%w)).
{ rewrite(f_equal(@globals 64 F)Exit:globals u=globals fin);exact Cf. }
pose proof(YBL s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_&_&Header).
set(P:=fun(b:word 64)(n:N)=>b=log/\n=YJ).
assert(G:YcY s hp P[r]).
{ split;[intros q[<-|[]];exact(conj(proj1 R)(YIx s hp log r R L))|intros q p[<-|[]][<-|[]];congruence]. }
destruct(YecX s u hp log r prior addr P[]Base Al G ltac:(intros c len[-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap(conj eq_refl eq_refl)Query M T K O Sel)
as(top&row&src&Created&_&Ptr&_&Grow&_&_&_&_&_&Ready&Empty&_&_&_&Name&_&Peers).
assert(Stable:forall k,Y46 k ->keeps_key k Ydj Ypo=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Table)Checked;exact(Yap _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf0).
assert(Su:YgKX u top tx src).
{ intros off peer I Slot Tr.
destruct(Owners hp n H Count off I)as(q&OldSlot&ReadyQ&Gap&_).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
destruct(Peers q ReadyQ Gap(Sep off q I OldSlot ReadyQ))as(Qu&_&Apart).
rewrite<-(Ya7 u top top q peer(proj1 Qu)(proj1 Tr)Eq);exact Apart. }
exact(YgKa u t top tx log(n+n2w 1)%w src key ret(YQ _ _ _ _ Sel M)Ptr(proj2 Grow)
Low After ltac:(rewrite Created;lia)ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf0 eq_refl);exact Cap)
Cu Ready(or_introl Empty)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)Ou Su Tail).
Qed.
End QbUJ.

Module QbUK.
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
Import QaB QbUH QbTY QbTU QbUJ QU QMz QLH QFX QrP QaC Qawx QQ QbL Qac Qb9 QGp Qawr QN Qas QD0 Qad Qcp.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.



Theorem YgKc {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:
mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
YFE s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDk=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YLR s hp outer target) ->
evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->
YtQ t tx log.
Proof.
intros M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&_&_&_&Inner&_&Cover&Choice)Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&_&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Sep:YgKX s hp tx outer).
{ intros off peer Io Cell R.
pose proof(Y3p s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
apply(proj2 Gr outer peer);[apply List.in_or_app;right;exact InO|apply List.in_or_app;right;exact Ip|].
exact(fun E=>Apart off peer Io Cell(eq_sym E)). }
assert(Q:YLR s hp outer target).
{ destruct(Query Miss)as[Early|Q];[exact(YgJT s tx hp log kb outer registry target Live Early)|exact Q]. }
exact(YgKb s t tx hp log kb outer registry target kb count ret M Live Low After Before Count Owners Sep Table Addr Q K Miss Run).
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++(old++fresh)++warm))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya7 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
assert(Sep:YgKX s hp tx r).
{ intros off peer Io Cell R.
pose proof(Y3p s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
exact(proj2 Gr r peer Iq' (List.in_or_app _ _ _(or_intror Ip)) (Ne r peer Iq Ip)). }
destruct(YaD Yz2 _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold Yz2 in Sel;rewrite evaluate_eqn in Sel;cbn[YDk evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcX _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yx r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yx r))s)in*.
assert(T:Ya u(strlit "inner")(Yx r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Ou:YtQ u tx log).
{ intros p j Hp C off Io;destruct(Owners p j Hp C off Io)as(peer&Cell&R&Gap&Hist).
exists peer;split;[exact Cell|split;[exact(Yh3 s u p peer eq_refl R)|split;[exact Gap|]]].
change(YkS(Yl u)log(w2n j)p peer);exact Hist. }
assert(Su:YgKX u hp tx r).
{ intros off peer Io Cell R;exact(Sep off peer Io Cell(Yh3 u s hp peer eq_refl R)). }
exact(YgKa u t hp tx log count r kb ret M H Fit Low After(proj1(Inner r I))J Cap Count
(Yh3 s u hp r eq_refl Tr)
(YeKu s u hp r kb eq_refl(YeLB s hp kb r Al Tr Earlier))
T Ku Ou Su Tail).
Qed.
End QbUK.

Module QEl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Ql7 QcM Qjg QhF QbNA QY QAZ Qd5 QaI QN Qaq Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import alignment.


Lemma Yk2 {F}(s:state 64 F)ws bs item:
YaC s ws item ->Ycd s ws bs ->88<=w2n ws/\w2n ws+40<=w2n bs.
Proof.
intros(_&_&_&_&Low&_& (_&Slot) &_&Gap&_)
(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
change sourceBase with 2701131776 in Low;lia.
Qed.

Lemma YgKd {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items ws item kb:
let owns:=Ymo ws item bs pl rows n bo arr tx log builder fence first in
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd s ws bs ->Ygx bs pl bo tx log msg fence items item ->
Yue s bs pl rows n bo arr tx log builder msg fence first items ->
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcY s hp owns(items++(old++fresh)++warm) /\
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
Proof.
intros owns C Placed Gap Ext Lay.
destruct(Ext hp old fresh warm Lay)as((Items&Pair) &_).
pose proof(Yk2 s ws bs item(proj1 C)Placed)as(Low&Span).
split.
- split;[|exact Pair].
intros q I;destruct(Items q I)as(R&A);split;[exact R|].
intros b len c k[Orig|[(-> & ->)|S]]Seg.
+exact(A b len c k Orig Seg).
+assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
specialize(A _ _ _ _ Early Seg);unfold YU in*;change(w2n(n2w 88:word 64))with 88 in A;lia.
+assert(Away:YU c k b len).
{ apply(Yfya s bs pl rows n bo arr tx log builder msg fence first items ws item kb C Gap);[|exact S].
left;do 4 right;exists q;split;[exists hp,old,fresh,warm;auto|exact Seg]. }
unfold YU in*;tauto.
- pose proof Lay as(H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj1 C)as(h&P&_&_&Base&Ready).
unfold Yo in H;rewrite P in H;injection H as<-.
intros b len[I|I];[exact(Bounds b len I)|exact(YkU s h ws item Base Ready b len I)].
Qed.
End QEl.

Module QbUL.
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
Import Parameters.
Import QaA Ql7 QcM Qjg QbTK QhF Qw3 QbNA QEl QY QAZ QIz QZ QaC Qd5 QgD Qb9 Qb8A QV4 QaI QN Qaq Qas QaQ Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.



Theorem YgKe {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated ws item kb prior:
let full:=Ymo ws item bs pl rows n bo arr tx log builder fence first in
let owns:=YS bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd s ws bs ->Ygx bs pl bo tx log msg fence prior item ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
w2n hp<=w2n top ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yo t top ->
(forall b len a,full b len ->YU b len log YJ ->YB b len a ->
memory t a=memory s a) ->
YcY t top full(next++updated) ->
(forall m,List.In m items ->exists q,List.In q updated/\Yx q=Yx m) ->
(forall r m,List.In r next ->List.In m items ->Yx r<>Yx m) ->
Yue t bs pl rows n bo arr tx log builder msg fence first next/\
Ycd t ws bs/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence next item.
Proof.
intros full owns items Lay Cache Placed Gap(h&os&fs&warm2&Post)Ws D B Grow Before After Pt Hold Group Cover Ne.
assert(Keep:forall b len a,owns b len ->YU b len log YJ ->YB b len a ->
memory t a=memory s a)by(intros b len a I;exact(Hold b len a(or_introl I))).
split.
{ refine(YgJ7 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated
Lay Before After Pt Keep _ Cover Ne).
exact(Yf2P t top _ full _(fun b len Own=>or_introl Own)Group). }
pose proof(Yk2 s ws bs item(proj1 Cache)Placed)as(Low&Span).
split.
{ apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a L U;apply(Keep(n2w 88)(w2n bs+80-88)).
- left;left;right;right;right;right;right;split;reflexivity.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
split.
2:{ intros b len c k I Seg.
destruct I as[I|[I|[I|[I|[I|[I|[I|(q&I&S)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact Seg]].
pose proof(proj2(proj1 Group q(List.in_or_app _ _ _(or_introl I)))c k b len(or_intror(or_intror Seg))S).
unfold YU in*;tauto. }
pose proof Lay as(_&_&_&_&Tx&Fm&Mf&Fh&_&_&Bl&Tl&Wl&_).
pose proof Post as(Ph&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr&_).
unfold Yo in Pt,Ph;rewrite Pt in Ph;injection Ph as<-.
assert(Cells:forall o spec,List.In spec(owner_rows o) ->
Yj t(owner_record o bs tx msg)(record_offset spec)=Yj s(owner_record o bs tx msg)(record_offset spec)).
{ intros o spec I;pose proof(YeXO o spec I)as Fit.
pose proof(w2n_lt hp);unfold Yj;destruct o;cbn[owner_record]in*.
- apply(Keep bs 80);[left;left;left;split;reflexivity|left;exact Before|].
unfold YB;rewrite Yq by lia;lia.
- apply(Keep tx 72);[left;right;split;reflexivity|right;exact After|].
unfold YB;rewrite Yq by lia;lia.
- apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YB;rewrite Yq by lia;lia. }
assert(From:forall q,List.In q((os++fs)++warm2) ->exists m,List.In m items/\Yx q=Yx m).
{ intros q I;apply List.in_app_or in I as[I|I].
- apply List.in_app_or in I as[I|I].
+destruct(Yf0M s t bs _ _ _ Bl Bo(Cells block_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;left;exact Im|exact E].
+destruct(Yf0M s t tx _ _ _ Tl To(Cells transaction_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact Im|exact E].
- destruct(Yf0M s t msg _ _ _ Wl Wo(Cells warm_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;right;exact Im|exact E]. }
destruct Cache as((h&H&A&Cap&Base&Ready) &Key&Buf&_).
pose proof(proj1 Lay)as P.
unfold Yo in H,P;rewrite P in H;injection H as<-.
split.
- exists top;split;[exact Pt|].
pose proof Post as(_&Al&Max&_).
refine(conj Al(conj Max(conj Base _))).
refine(Yis s t hp top ws item Ready Grow Ws D B _).
intros b len a Reg Cell;apply(Hold b len a(or_intror Reg));[|exact Cell].
destruct Reg as[(-> & ->)|Seg];[left;lia|].
pose proof(Gap log YJ b len ltac:(tauto)Seg);unfold YU in*;tauto.
- split;[exact Key|split;[exact Buf|]].
exists top,os,fs,warm2;split;[exact Post|].
intros q I b len c k Reg Seg.
destruct(From q I)as(m&Im&E);destruct(Cover m Im)as(r&Ir&Eq).
assert(Ir':List.In r(next++updated))by(apply List.in_or_app;right;exact Ir).
pose proof(Ya7 t top top q r(proj1(proj1 Gr q I))(proj1(proj1 Group r Ir'))(eq_trans E(eq_sym Eq)))as ->.
exact(proj2(proj1 Group r Ir')b len c k(or_intror Reg)Seg).
Qed.
End QbUL.

Module QbUM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QbUL Qir Ql7 Qjg QhF QbTM QbTS QbTT QbTZ QbTY QbTU QbNA QEl Qah QU QAZ QK4 QMz QrP QZ QaC Qawx QkU QQ Qb9 Qawr Qbj QaI QN Qas QD0 Qazt Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Local Lemma decided_refl(a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem YgKf {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret ws item:
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd s ws bs ->Ygx bs pl bo tx log msg fence items item ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
YFE s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDk=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YLR s hp outer target) ->
evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->
exists next,(Yue t bs pl rows n bo arr tx log builder msg fence first next/\
Ycd t ws bs/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence next item) /\
(forall r,List.In r items ->exists q,List.In q next/\Yx q=Yx r) /\
(forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->
exists q,List.In q next/\Yx q=hp).
Proof.
intros Cache Placed Gap RMt M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(YgKd s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items ws item kb Cache Placed Gap Ext Lay)as(Gr&Bounds).
set(owns:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&BE&_).
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))
by exact(Yap _ _(proj1 ws_pointer_after_init) (Yqp,s) (proj1 M)eq_refl _ _ Run).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YLR s hp outer target).
{ destruct(Query Miss)as[Early|Q];[exact(YgJT s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YSd outer active).
assert(Group:YcY s hp owns(outer::(items++rest))).
{ apply(YwK s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrK _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yx outer<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrK _ _ _)I0)))]. }
destruct(YgJN s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&_).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(YgKe s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(src::items)(row::rest)
ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia)BLog After Pt Keep _ _ _).
+apply(YwK t stop owns(src::row::(items++rest)));[|exact Gt].
intros q[<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+intros q Iq;destruct(bool_decide(Yx q=Yx outer))eqn:E.
*apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
*exists q;split;[right;apply YrK;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+intros q m[<-|Iq]Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _(or_intror Im))))as(B&_&Wide&Rep).
pose proof(YcA s hp _ _ _ _ Rep B Wide(Yx m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in*;lia.
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya7 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YSd r items).
assert(Group:YcY s hp owns(r::(rest++active))).
{ apply(YwK s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YrK _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yx r<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YrK _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeLB s hp kb r Al Tr Earlier)as Q.
destruct(YgJ9 s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&_).
exists(row::rest);split.
+refine(YgKe s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(row::rest)active
ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia)BLog After Pt Keep Gt _ _).
*intros m Im;exists m;auto.
*intros a m[<-|Ia]Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(YrK _ _ _)Ia))Im)].
+split.
*intros a Ia;destruct(bool_decide(Yx a=Yx r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply YrK;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
*intros last C Two.
pose proof(YgJM s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I)))))Run)as Updates.
destruct(Yecm s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner
Count Low ltac:(lia)(or_intror After)Pair K Q Updates Run)as(Ct&Room&_).
unfold journal_key in C;rewrite Ct in C;injection C as<-.
rewrite Yq in Two by(change(dimword 64)with 18446744073709551616;unfold YbE in Room;lia);lia.
Qed.
End QbUM.

Module QbUN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbMb QvS QbTY QbTU Qar QU QAZ QLH QrP QtN QaC QkU QQ QaxI Qawr Qas QD0 QbUK QbUM Ql7 Qjg QbNA QhF Qw3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Theorem YgKg {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count ws item:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd s ws bs ->Ygx bs pl bo tx log msg fence items item ->
mapped s ->G s ->YFE s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDk=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YLR s hp outer target) ->
evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->
G t ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
G t/\exists next,Ybw t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next/\
Ycd t ws bs/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence next item.
Proof.
intros G builder Cache Placed Gap M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(YgKf s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret ws item Cache Placed Gap RM
M Rows State Before L After Older Addr K Table Query Run)as(next& (Ext&Saved) &Old&New).
pose proof(YgKc s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(YgJU s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
(proj1(proj1 Gs))State L After Older Buf Hp Addr K Table Query Run)as(last&sources&C&Cap&Dir&Targets&Low&Change).
split;[exact Gt|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_&_&_&_&_&_&_&_&_&Cover&_).
assert(Kept:forall p,Yf1 registry p ->exists q,List.In q next/\Yx q=p).
{ intros p R;destruct(Cover p R)as(r&I& <-);exact(Old r I). }
destruct Change as[(_& ->)|(Two&fresh&A&_& ->)];[exact Kept|].
intros p(src& [<-|I] &Id&Width).
- rewrite<-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End QbUN.

Module QbUO.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 Qcw QY QT Qah QU Qan Qaj QlK QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YgKh input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ya9 start ws ->w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd s ws bs ->Ycd t ws bs/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YEF s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yam s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
pose proof Placed as(l&r&Min&tab&_&_&_&_&Slot&Below&_).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold QY.Yj in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qaj.YR guestAst _ initial D)).
assert(W:YGj(Yh guestFn_get_account_optional)s
(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Ykc input ctxt initial k sys after_block_read en D Sys
(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(Y1U en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf5w en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfwu ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(Yfwt ws(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)
as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
split.
{ apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
refine(YO2 t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YgJZ s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next&N&Grow&_).
unfold Yo in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yis s t hp stop ws item C Grow _ Dom B _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtL s hp item Ready b len Seg);lia.
Qed.
End QbUO.

Module QbUP.
Import QcB QdE.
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
Import QGb Qjg QhF QbTg QbUO Qw3 QvS Qqp QbTU QDI QbTD Qar QT QU Qan QrP QaC QQ QbT QsN QnT Q47 Qab Qai QJ Qcd Qac Qaa QN QG QD0 Qd0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation body:=(Yh guestFn_set_storage).

Theorem YgKi input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
account_key_phase true s tx target ->YeS s bs target ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
Ya9 start ws ->Ycd s ws bs ->
YbF s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(YEL s ->YEL en) /\Ycd en ws bs/\
YbF en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
YFE en tx prior log kb address lo items hp outer registry count/\
evaluate(Yqp,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Work Placed Cache Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgIx s t target kb ret M Addr Key Run)
as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgJh input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(Yif s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
destruct(YgKh input ctxt s0 k sys account after v lower ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P Read ltac:(lia)Work ltac:(lia)target
(account_key_phase_frame true s account tx target Entry Phase)
(Yif s account bs target Entry Block)Arg
(YcK s account ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Entry Cache)
(Yom s account ws bs Entry Placed))as(Pa&Ca).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgJO head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)
as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(Yom after x ws bs E Pa)|].
split;[exact(YcK after x ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first E Ca)|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End QbUP.

Module QbUQ.
Import QcB QdE.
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
Import QGb Qjg QhF QbT8 Qw3 QvS Qqp QbUG QbUN QbUP QDI QbNA Qar QT QU Qan QrP QaC QQ Qai QJ Qcd QeI QaR QN QG Qad Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem YgKj input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbW y bs tx ->w2n target+20<=w2n bs ->
Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->
Ya9 start ws ->Ycd y ws bs ->
YbF y ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence L item ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z/\exists next,R z next/\Ycd z ws bs/\
YbF z ws item kb bs pl rows n bo arr tx log builder msg fence first/\Ygx bs pl bo tx log msg fence next item.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Work Placed Cache Sep Kpl Older Above Packet Body Bound.
destruct(YgIn y bs pl rows n bo arr tx log builder msg fence first target
(Yp3 y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Position)as(Phase&Block).
destruct(YgKi input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Work Placed Cache Body Bound)
as(en&fin&hp&outer&registry&count&_&Pe&Ce&Me&Ge&We&A&K&T&Selected&Update&Frame).
pose proof(YgKW head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above ltac:(lia)A K T Update)as Gf.
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Selected as(_&_&_& (_&_&_&_&He&_) &_).
unfold Yo in H,He;rewrite He in H;injection H as<-.
specialize(Bounds packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(YgKg head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count ws item
Ce Pe Sep Me Ge Selected Before ltac:(lia)After Older ltac:(lia)Floor A K T ltac:(intros;left;lia)Update Gf We)
as(_&next&Wf&Pf&Cf&Gap).
split;[exact(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exists next;split.
2:{ split;[exact(Yom fin z ws bs Frame Pf)|].
split;[exact(YcK fin z ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cf)|exact Gap]. }
exact(YcN fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End QbUQ.

Module QbUR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Ql3 QT Qax QcG Qft QfO Q2b Qao QJ QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbT4.
Theorem YgKk {F}(s en:state 64 F)hp:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yz ->
reached(Yh guestFn_op_sstore)s Yco en ->
exists top,Yo en top/\w2n hp<=w2n top<=w2n Yz.
Proof.
intros C H Lim At.
assert(Check:excludes_site YlQ Yl2(Yh guestFn_op_sstore)=true)by(vm_compute;reflexivity).
refine(Ym9(Yh guestFn_op_sstore)s(w2n hp)C _ YgIh YgIi
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))_ _ At eq_refl).
intros p u args R Here.
pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _ C Check R)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
End QbUR.

Module QbUS.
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
Import QGb Qjg QhF Qw3 QvS Qqp QbNV QbTr QbTs QDI QbNA Qiz Qar QY QT Qan QrP Qap QaC QdH QQ Qa8 QsN Q47 Qab Qai Qao QJ Qcd Qaa QN Qa2 QG Qaz Qby Qd0 Qae QbSv Qad QbUR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem YgKl input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->Ycd h ws bs ->Ykl pl bs msg cache ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
Ycd t ws bs/\exists next,
YbF t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence items next/\Ykl pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YgK2 head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Slab&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YgK3 h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(YLO x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhb h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Ph
(fun a L H=>Slab a ltac:(lia)H))as Pc.
destruct(YgIS input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(Yif x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep K88 ltac:(lia)PW Pc Loc
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time)as(Pz&next&Cz&GapZ&LocZ&Carry).
split;[exact Pz|exists next;split;[exact Cz|split;[exact GapZ|split;[exact LocZ|]]]].
intros base Hbase;apply(Carry base).
intros u0 Path.
pose proof(proj1 Cache)as(cursor&Pcursor&_&Bound&_).
unfold Yo in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as<-.
destruct(YgKk h u0 base(proj1 M)Hbase Bound(Yn _ _ _ _ _ _ Body Path))as(top&Pt&Growth&_).
exists top;auto.
Qed.
End QbUS.

Module QbUT.
Import QcB QdE Qas Qb9C.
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
Import QGb Qjg QbT3 QhF QbTj Qw3 QvS Qqp QbNV QbTk QbTl QbTv QbTr QbTs QDI QbNA Qiz Qar QY QT QU Qan QrP Qap QaC QdH QQ Qa8 QsN Q47 Qab Qai Qao QJ Qcd QeI Qac Qaa QN Qa2 QG Qaz Qby Qd0 Qae QbSv Qad QbUR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgKm input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
Yav(YIS pl)cache ->
w2n pl+64<=w2n ws ->Ycd h ws bs ->Ykl pl bs msg cache ->
(w2n target+20<=w2n bs \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
YbW x bs tx ->Ycd t ws bs/\exists next,
YbF t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence items next/\Ykl pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YMM h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgK6 input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target YoM read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)
as((Gz&Rz) &_).
destruct(YgK2 head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b YoM read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YgK3 h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(YLO u target read_args op ol ort(Yc2 _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhb h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgIS input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(Yif u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgJk z bs pl rows n bo arr tx log builder msg fence first target RMz
(proj2(YdM x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgJs x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
destruct(YgIg input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(Yif z c bs target Close Kz)
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ K88 ltac:(lia)PW(Yom z c ws bs Close Pz)LocZ
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time)as(PlacedOut&nextOut&CacheOut&GapOut&LocOut&Second).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase X Clear FitX.
refine(Second base _ X(First base _ X Clear FitX)FitX).
-
intros u0 Path.
pose proof(proj1 Cache)as(cursor&Pcursor&_&Bound&_).
unfold Yo in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as<-.
destruct(YgKk h u0 base(proj1 M)Hbase Bound(Yn _ _ _ _ _ _ Body Path))as(top&Pt&Growth&_).
exists top;auto.
-
intros u0 Path.
pose proof(proj1 Cache)as(cursor&Pcursor&_&Bound&_).
unfold Yo in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as<-.
destruct(YgKk h u0 base(proj1 M)Hbase Bound(Yn _ _ _ _ _ _ Original Path))as(top&Pt&Growth&_).
exists top;auto.
Qed.
End QbUT.

Module QbUU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QrP Qw2 Qawx QaC QCF QzD.
Open Scope N_scope.

 
Lemma YCV {F}(x:state 64 F)bs pl rows n bo arr tx floor log old key address builder msg fence first lo L:
w2n key+128<=w2n log+YJ ->
Ybw x bs pl rows n bo arr tx floor log old address builder msg fence first lo L ->
Ybw x bs pl rows n bo arr tx floor log key address builder msg fence first lo L.
Proof.
intros Low(prior& (rn&Count&Cap&Dir&Rest) &Floor).
exists prior;split;[|exact Floor].
exists rn;refine(conj Count(conj Cap(conj _ Rest))).
destruct Dir as(hp&outer&members&Eq&Grow&Id&Live&History).
exists hp,outer,members;refine(conj Eq(conj Grow(conj Id(conj _ History)))).
destruct Live as(Ts&Slot&Base&Align&Heap&Fit&J&Capacity&Rows&Owned).
refine(conj Ts(conj Slot(conj Base(conj Align(conj Heap(conj Fit(conj J(conj Capacity(conj _ Owned))))))))).
destruct Rows as(Root&Limit&Each&Apart).
refine(conj Root(conj Limit(conj _ Apart))).
intros r I;destruct(Each r I)as(Tr& (Size&_) &Bound&Far).
exact(conj Tr(conj(conj Size(N.le_trans _ _ _ Low Bound))(conj Bound Far))).
Qed.
End QbUU.

Module QbUV.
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
Import QT QN Qad Qae Qcb QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa3 Qa1.
Import list.
Import QaKS QJ Qah Qj2 Qax Ql3 QcG Qcs Qqh Qcv QaS QbN Qdy Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjb QjX QmN QbK Qav Qvt Qbl QG Qa1 Qk2 Qam.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QFN QT7 Q8O Qp8 QU Qaf Qawt Qaws Qbo Qaa Qac.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition YgKn(p:prog 64):=match p with Dec k One(Var Global g)_=>bool_decide(k=strlit "key") &&bool_decide(g=Yee)|_=>false end.
Definition YgKo:=match normal_tail_target YgKn[]opcode with Some(Dec _ _ _ q)=>q|_=>Skip end.
Definition YgKp(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "set_storage")|_=>false end.
Definition YgKq:list(exp 64):=[Var Local(strlit "target");Var Local(strlit "key");Var Local(strlit "new_value")].
Definition YgKr:=Seq(Call(Some(None,None))(strlit "set_storage")YgKq)
(Seq(discard "pc_add"[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0)))).
Lemma YgKs:normal_tail_target YgKn[]opcode=Some(Dec(strlit "key")One(Var Global Yee)YgKo) /\
normal_tail_target YgKp[strlit "key"]YgKo=Some YgKr/\keeps_key Yee YeL1 opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbUV.

Module QbUW.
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
Import QbTk QT QU QtS Qzu QjV Qao QJ QN Qa2 Qjh Qzw QdZ QbTs QT7 Q8O QbUV QAA Qap QQ QY.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma YgKt {F}(h x:state 64 F)ev cm target kb site args p ls rt:
mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach opcode h site x ->YN site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
p=Yh guestFn_set_storage/\
Ya(set_locals ls(dec_clock x))(strlit "addr")target/\
Ya(set_locals ls(dec_clock x))(strlit "key")kb.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell At Here En.
assert(T:Ya x(strlit "target")target).
{ destruct(Yyh YgJq(strlit "set_storage")opcode
YoM h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(YgK3 h mid ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell
(YCp _ _ _ _ _ Prefix))as T.
unfold Ya;rewrite(YiH(strlit "target")YoM _ _ _ ltac:(vm_compute;reflexivity)Rest);exact T. }
assert(K:Ya x(strlit "key")kb).
{ destruct(Yyh YgKn(strlit "set_storage")opcode
(Dec(strlit "key")One(Var Global Yee)YgKo)h x site args eq_refl At Here)as(mid&Prefix&Rest).
destruct evm_startup_checks as(_&_&Closed&_).
pose proof(proj2(YpC _ _ Closed _ _ _ _(proj1 M)(proj2(proj2 YgKs))
(YCp _ _ _ _ _ Prefix)))as G.
apply YlP in Rest;destruct Rest as[[->_]|(v&E&_&Next)];[contradiction|].
change(FLOOKUP(globals mid)Yee=Some v)in E;rewrite G in E;unfold Yee in E;rewrite Kb in E;injection E as<-.
unfold Ya;rewrite(YiH(strlit "key")YgKo _ _ _ ltac:(vm_compute;reflexivity)Next).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(YfB _ _ _ _ _ _ At Here)as Args.
change(List.In args[YgKq])in Args;destruct Args as[<-|[]].
destruct En as(vs&A&Look&_).
unfold Ya in T,K;cbn[YgKq OPT_MMAP eval]in A;rewrite T,K in A.
destruct(FLOOKUP(locals x)(strlit "new_value"))as[value|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(Yc2 _ _ _ _(proj1 M)At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
repeat split;reflexivity.
Qed.
End QbUW.

Module QbUX.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbg QOJ QanM QmY QT QtS Qzu QeA QjV Qao Qac Qjh QN Qa2.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Import QbTk QbU6.
Definition write_calls f:=Y3o f||
List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["get_storage_original";"get_storage";"credit_state_gas_refund";"charge_state_gas"]).
Definition YgKu(p:prog 64):=match p with
|Seq(Call _ f _)_=>bool_decide(f=strlit "set_storage")
|_=>false end.
Definition YgKv:=Eval vm_compute in match first_mark_before_call YgKu(strlit "set_storage")
opcode with Some p=>p|None=>Skip end.
Local Example YgKw:contextual_prefix_check YMN YgKu write_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgKx {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=Yi ->P(Yl h) ->
(forall p,YMN p=true ->YdtZ opcode h P p) ->
YlC opcode h P write_calls ->
lreach opcode h site x ->YN site(strlit "set_storage")args ->
P(Yl x).
Proof.
intros C Init Leaf Calls At Here.
destruct(Yyh YgKu(strlit "set_storage")opcode
YgKv h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Ydte _ h P YMN YgKu write_calls _ _ _ _ C
Leaf Calls Prefix YgKw(lr0 _ _)Init)as Ready.
unfold YgKv in Rest.
apply YeD in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]].
- contradiction.
- destruct(call_leaf _ _ _ _ _ Branch)as(_& ->);exact Ready.
- exfalso;refine(YmZ _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QbUX.

Module QbUY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbUX QOu QbTk QbU6 QbU8 QbU7 Qiz QT Qce Qap QbU Qbq QAA QQ QbT Qab Qao QJ Qac QhT QN Qa2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YgKy {F}(h t:state 64 F)ev(P:state 64 F->Prop)r lower site0 x0 args0:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall x y,mapped x ->Yle x y ->P x ->P y) ->
(forall site f args x body ls rt v z,
(prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->YN site f args ->P x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->YN site0(strlit "set_storage")args0 ->P x0.
Proof.
intros M Ev Fr Frame Move Write Init Run Time At Here.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDh L))Ev). }
apply(Frame(Yl x0)x0 eq_refl).
refine(YgKx h x0 P site0 args0(proj1 M) (Frame h(Yl h)eq_refl Init)_ _ At Here).
- intros q Check x z o L Body Normal Px.
assert(Flow:YaW o).
{ destruct o as[res|];[destruct res|];try exact Logic.I;try contradiction;
destruct q;cbn[YMN QhT.Ysu]in Check;try discriminate Check;
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;repeat match type of Body with context[match ?x with _=>_ end]=>destruct x end;discriminate. }
exact(Frame z(Yl z)eq_refl(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ L))
(YgKK h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)(Frame(Yl x)x eq_refl Px))).
- intros site x f args body ls rt L Call Check En z v Body Pre.
apply(Frame z(Yl z)eq_refl).
pose proof(Frame(Yl x)x eq_refl Pre)as Px.
pose proof(Yac _ _ _ _ L)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Visit Call En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Cases: (prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") \/
Ydr(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true).
{ unfold write_calls,Y3o in Check;repeat rewrite orb_true_iff in Check.
destruct Check as[[A|B]|C];[left;now left|apply bool_decide_spec in B;left;right;now left|].
apply List.existsb_exists in C;destruct C as(n&In&E);apply bool_decide_spec in E;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];[left;auto|left;auto|right;reflexivity|right;reflexivity]. }
destruct Cases as[Ok|Gas].
+exact(Write site f args x body ls rt v z Ok L Call Px En Body ltac:(lia)).
+exact(Move x z Mx(Y36 x z ev f args body ls rt _ Mx Fr(Active site x L)Gas En Body Logic.I)Px).
Qed.
End QbUY.

Module QbUZ.
Import QcB QdE Qas Qb9C.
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
Import QbU5 QGb QZ6 Qjg QbMc QbNW QhF QOu QbMb Qw3 QvS Qqp QbN0 QbNV QbTn QbU8 QbTo QbTv QbU4 QbUS QbUT QbTr QDI QbNA QbN7 QbUY QaWv Qar QY QT Qun Qce Qvz Qan QrP Qap Qh3 QaC QAA QdH QQ Qa8 QsN Qab Qai Qao QJ Qcd QeI Qaa QN Qa2 QG Qaz Qby Qd0 Qae QbSv Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgKz input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
Yav(YIS pl)cache ->
(w2n target+20<=w2n bs \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->
w2n pl+64<=w2n ws ->Ycd h ws bs ->Ykl pl bs msg cache ->
G h ->R h items ->
YbW h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->YN site0(strlit "set_storage")args0 ->G x0/\R x0 items/\YbW x0 bs tx/\
Ycd x0 ws bs/\exists next,
YbF x0 ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence items next/\Ykl pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position PW Ph Loc Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Forest:exists beg last,88<=beg/\YsR h ws bs beg last).
{ pose proof(proj1 Links)as(hp&_&_&_&Hp&_&Limit&BT&TF&FM&MF&FH&Bs&_).
pose proof(proj1 Cache)as(_&_&_&_&_&W&_).
destruct Ph as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
exists beg,last;split;[exact Min|].
refine(Yfzy h h ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
set(C:=fun u:state 64 HostMemory=>Ycd u ws bs/\exists next,
YbF u ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence items next/\Ykl pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u/\R u items/\YbW u bs tx/\C u).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim;lia. }

refine(YgKy h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _(conj Gh(conj Rh(conj Ih(conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ Clear _=>Clear)))))))))Run Time At0 Here0).
- intros x y Eq(Gx&Rx&Ix&Px&row&Cx&Sx).
exact(conj(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj(YdM x y bs tx Eq Ix)
(conj(Yom x y ws bs Eq Px) (ex_intro _ row(conj
(YcK x y ws row kb bs pl rows n bo arr tx log builder msg fence first Eq Cx)Sx)))))).
- intros x y Mx Op(Gx&Rx&Ix&Px&row&Cx&Sx).
split;[exact(YNf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(YyO x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl&Dm&B&W).
split.
2:{ split.
- apply(Yhb x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
- exists row;split;[|exact Sx].
refine(YxQ ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl. }
exact(YgKH x y bs pl rows n bo arr tx log builder msg fence first kb
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia)Order Gl Dm B(or_introl W)).
- intros site f args x p ls rt v z Split At Here(Gx&Rx&Ix&Px&row&Cx&Sx)En Body Bound.
assert(Keep:(G z/\ R z items) /\(YbW x bs tx ->YbW z bs tx) ->C z ->Inv z)
by(intros((A&B) &F)Cz;exact(conj A(conj B(conj(F Ix)Cz)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDh At))Ev)as Ex.
destruct(YIC h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YfyG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_&CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
2:{ split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)].
apply(Yhb x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(YuB ev a0 Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
refine(YgKH x z bs pl rows n bo arr tx log builder msg fence first kb
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia)Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia. }
+destruct(proj2(YgK1 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &L).
apply(Keep(conj Post Iwarm)).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDh At))Ev)as Ex.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwC)as ->.
set(e:=set_locals ls(dec_clock x))in*.
destruct(YfyV head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mx Fr Ex(All site x At) (Yit x e fl ev c d eq_refl Car)L
Order PL Gap After O BA Low(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body)
as(Wz&_&_&_&Cz).
split.
*apply(Yhb x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia||assumption.
*exists row;split;[|exact Sx].
exact(Cz ws row kb(YcK x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+apply Keep.
*exact(YgK6 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
*exact(YgKl input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+apply Keep.
2:{ exact(YgKm input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap PW Ph Loc Position Gh Rh At Here En Body Bound Ix). }
destruct(YgKG input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position ltac:(lia)Forest Gh Rh At Here En Body Bound)as(Post&CurIx&_);exact(conj Post CurIx).
Qed.
End QbUZ.

Module QbUa.
Import Qas Qb9C QcB QdE.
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
Import QbU9 QGb QZ6 Qjg QbMc QbNW QhF QOu Qw3 QvS Qqp QbUQ QbN0 QbNV QbTk QbTl QbTn QbU8 QbTo QbTv QbU4 QbUS QbUT QbTr QbUU QbUW QDI QbNA QbN7 QbUZ Qiz QaWv Qar QY QT Qun Qce Qvz Qan QrP Qap Qh3 QaC QaU QAA QdH QQ Qa8 QsN Qab Qai QJ Qcd QeI Qac Qaa QN Qa2 QG Qaz Qby Qd0 Qae QbSv Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgL0 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
Yav(YIS pl)cache ->
w2n target+20<=w2n bs ->w2n log+YJ<=w2n bo ->w2n log+YJ<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->Ycd h ws bs ->Ykl pl bs msg cache ->
G h ->R h items ->
YbW h bs tx ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->
G t/\exists L,R t L/\Ycd t ws bs/\exists next,
YbF t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence L next/\Ykl pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Target LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time.
assert(Position:w2n target+20<=w2n bs \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64))by now left.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Forest:exists beg last,88<=beg/\YsR h ws bs beg last).
{ pose proof(proj1 Links)as(hp&_&_&_&Hp&_&Limit&BT&TF&FM&MF&FH&Bs&_).
pose proof(proj1 Cache)as(_&_&_&_&_&W&_).
destruct Ph as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
exists beg,last;split;[exact Min|].
refine(Yfzy h h ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
set(C:=fun(u:state 64 HostMemory)L=>Ycd u ws bs/\exists next,
YbF u ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence L next/\Ykl pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u/\exists L,R u L/\C u L).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim;lia. }

refine(YgKM h t ev Inv r lower M Ev Fr _ _(conj Gh(ex_intro _ items(conj Rh(conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ Clear _=>Clear)))))))))Run Good Time).
- intros x y Mx Op(Gx&L&Rx&Px&row&Cx&Sx).
split;[exact(YNf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
exists L;split;[exact(YyO x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After Op Rx)|].
destruct Op as(Gl&Dm&B&W).
split.
+apply(Yhb x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
+exists row;split;[|exact Sx].
refine(YxQ ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here(Gx&L&Rx&Px&row&Cx&Sx)En Body Bound.
assert(Keep:(G z/\ R z items) /\(YbW x bs tx ->YbW z bs tx) ->C z items ->Inv z)
by(intros((A&B) &_)Cz;exact(conj A(ex_intro _ items(conj B Cz)))).
cbn[YVk List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDh At))Ev)as Ex.
destruct(YIC h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YfyG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior(n2w 0)address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_&CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia.
- split;[exact Gz|exists L;split;[exact Rz|split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)]]].
apply(Yhb x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
+apply S;intro Bad;pose proof(YuB ev a0 Fr Bad);lia.
+apply W;right;lia.
+apply W;left;destruct Order;lia. }

+destruct(proj2(YgK1 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).

pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDh At))Ev)as Ex.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwC)as ->.
set(e:=set_locals ls(dec_clock x))in*.
destruct(YfyV head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior(n2w 0)address lo L v Mx Fr Ex(All site x At) (Yit x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body)
as(Wz&Gz&Rz&_&Cz).
split;[exact Gz|exists L;split;[exact Rz|split]].
*apply(Yhb x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia||assumption.
*exists row;split;[|exact Sx].
exact(Cz ws row kb(YcK x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+apply Keep.
*exact(YgK6 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
*exact(YgKl input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+assert(Ix:YbW x bs tx).
{ destruct(YMM h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKN head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache YoM u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(YdM end0 x bs tx Close).
exact(proj2(YgK6 input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target YoM read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)Iu). }
apply Keep.
2:{ exact(YgKm input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap PW Ph Loc Position Gh Rh At Here En Body Bound Ix). }
destruct(YgKG input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position ltac:(lia)Forest Gh Rh At Here En Body Bound)as(Post&CurIx&_);exact(conj Post CurIx).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YgKt h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Top Away Ptr Cell At Here En)
as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(YgKz input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position PW Ph Loc Gh Rh Ih Run Time At Here)as(_&R0&Ix&P0&q&C0&S0&Loc0).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcN x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(YgKj input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(YCV y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)
PL Before After LB BA LF Sponge Nib OriginHead(YdM x y bs tx eq_refl Ix)Target Addr KeyArg Work
(Yom x y ws bs eq_refl P0) (YcK x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz&next&Wz&Pz&Cz&Sz).
split;[exact Gz|exists next;split;[|exact(conj Pz(ex_intro _ q(conj Cz(conj Sz Loc0))))]].
refine(YCV z bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next _ Wz).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End QbUa.

Module QbUb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QOu QT Qa3 QAT Qap QbU Qh3 QaU QT3 QQ Qhz Q3O QJ QN QEo.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QbU7 Qcg Qd4 Qj7 QkW QY QZ QaF QbF.
Lemma YgL1 {F}(x z:state 64 F)ev rec:
globals z=globals x ->
(forall i,List.In i[8;16;232] ->Yj z ev i=Yj x ev i) ->
Ya3 x ev rec ->Ya3 z ev rec.
Proof.
intros G W(E&R&B&b&sp&cap&fp&top&Ptr&Sp&Cap&Rest).
split;[unfold YF;now rewrite G|split;[now rewrite G|split;[unfold Ybh;now rewrite G|]]].
exists b,sp,cap,fp,top;rewrite !W by(cbn;auto);rewrite G;auto 8.
Qed.

Lemma YgL2 {F}(x z:state 64 F)ev rec f args p ls rt r:
mapped x ->YH ev ->Ya3 x ev rec ->
Ydr(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->Ya3 z ev rec.
Proof.
intros M Fr Live Name En Run Good.
pose proof Live as(Ev&Cur&Base&Pl).
pose proof(proj1 M)as C.
pose proof(proj1(Y36 x z ev f args p ls rt r M Fr Ev Name En Run Good))as G.
assert(Placed:Ygq z ev ->Ya3 z ev rec).
{ intros P;split;[unfold YF;now rewrite G|split;[now rewrite G|split;[unfold Ybh;now rewrite G|exact P]]]. }
assert(Far:forall j,List.In j[8;16;232] ->forall i,List.In i[64;72;192] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ destruct Fr as(_&Hi&_);change scratchEnd with 2965299200 in Hi.
intros j J i I Eq;apply(f_equal w2n)in Eq.
cbn[List.In]in J,I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply Ymc in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QAT.YeXf)as ->.
exact(Placed(YdAb(set_locals ls(dec_clock x))z ev r M Fr Ev Pl Run Good)).
- exact(Placed(YdAc x z(strlit "charge_gas")args p ls rt ev r eq_refl M Ev Pl En Run)).
- exact(Placed(YdAc x z(strlit "pc_add")args p ls rt ev r eq_refl M Ev Pl En Run)).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YfZT)as ->.
destruct credit_writes_checked as(A&K&W).
refine(YgL1 x z ev rec G _ Live);intros j J.
exact(YGl(set_locals ls(dec_clock x))z ev _ _ r C Ev A K W credit_cw Run _(Far j J)).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QT3.charge_lookup)as ->.
destruct state_charge_writes_checked as(A&K&W).
refine(YgL1 x z ev rec G _ Live);intros j J.
exact(YGl(set_locals ls(dec_clock x))z ev _ _ r C Ev A K W charge_cw Run _(Far j J)).
Qed.
End QbUb.

Module QbUc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QbU6 QbU8 QbUb Qiz QY QT QZ Qap QaK QaG QbU QaU Qbq QpP QQ QbT Qab QdW Qcg Qao QJ Qac Qag QhT QN Qa2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma YgL3 {F}(h x z:state 64 F)ev rec q r:
code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->
YMN q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaW r ->Ya3 x ev rec ->Ya3 z ev rec.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow Live.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylx(fun _=>false)q=true).
{ destruct q;cbn[Ysu]in Check;try discriminate Check;
cbn[Qag.Ylx Qac.Ylx];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf5 _ NoCalls q Read x z r(Yc2 _ _ _ _ C At)Run)as Eq.
exact(YhZ x z ev rec Eq Live).
- destruct q;try discriminate Sq.
lazymatch type of Sq with Yvn _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
refine(YgL1 x z ev rec(proj2(Ybj _ _ _ _ Run))_ Live).
intros j J;unfold QY.Yj.
apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));intro Eq.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
apply(f_equal w2n)in Eq;cbn[List.In]in J.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem YgL4 {F}(h t:state 64 F)ev rec r lower:
mapped h ->YH ev ->
(forall site f args x body ls rt v z,List.In f YVk ->
lreach opcode h site x ->YN site f args ->Ya3 x ev rec ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya3 z ev rec) ->
Ya3 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ya3 t ev rec.
Proof.
intros M Fr Write Init Run Good Time.
refine(YEc opcode h(fun u=>Ya3 u ev rec)YMN YgKI M _ _ _ YgKJ r t Init Run _).
- intros x y Mx Eq D B;exact(YhZ x y ev rec Eq).
- intros q Check x o z L Px Body Flow.
exact(YgL3 h x z ev rec q o(proj1 M)(proj1 Px)Fr Check L Body Flow Px).
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgKI in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbQ 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
exact(YhZ x z ev rec Eq Px).
+exact(YgL2 x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+apply Ymc in W.
pose proof((proj1(List.forallb_forall _ _))YgKL f W)as Quiet.
destruct(YcF _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End QbUc.

Module QbUd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbUb QbUc QbHk QY QT Qvz QZ Qap Qh3 QaU QQ Qbc Qcg Qao QJ QN Qa2 Qaz Qby.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Definition YgL5:=List.map strlit["warm_storage_key";"get_storage_original";"get_storage";"set_storage"].

Theorem YgL6 {F}(h t:state 64 F)ev rec r lower kb bs:
mapped h ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,List.In f YgL5 ->
lreach opcode h site x ->YN site f args ->Ya3 x ev rec ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya3 z ev rec) ->
Ya3 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ya3 t ev rec.
Proof.
intros M Fr Key Fit Room Sk Write Init Run Good Time.
refine(YgL4 h t ev rec r lower M Fr _ Init Run Good Time).
intros site f args x body ls rt v z W L Here Px En Body Bound.
assert(NoWrap:w2n(YE bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x/\ (YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52) \/Ya3 z ev rec).
{ destruct W as[<-|[<-|I]].
- destruct(YwS guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G&Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(Yc2 _ _ _ _(proj1 M)L)as C.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
destruct(YLw(set_locals ls(dec_clock x))z v(YE bs)C(Sk site x L)NoWrap Body)as(G&_&_&_&Frame&_).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Px En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
refine(YgL1 x z ev rec G _ Px);intros j J.
destruct Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply Yq;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold Yj;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End QbUd.

Module QbUe.
Import QcB QdE Qas Qb9C.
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
Import QbU5 Qjg QbMc QOu QbMb QvS Qqp QbN0 QbTn QbU8 QbTo QbTv QbU4 QbTr QDI QbNA QbUY QaWv Qar QY QT Qce Qan QrP Qap QaC QAA QdH QQ Qa8 QsN Qab Qai Qao QJ Qcd QeI Qaa QN Qa2 QG Qaz Qby Qd0 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgL7 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
Yav(YIS pl)cache ->
(w2n target+20<=w2n bs \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->
w2n pl<=w2n ws ->
(exists beg last,88<=beg/\YsR h ws bs beg last) ->
G h ->R h items ->
YbW h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->YN site0(strlit "set_storage")args0 ->G x0/\R x0 items/\YbW x0 bs tx.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position Below Forest Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u/\R u items/\YbW u bs tx).

refine(YgKy h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _(conj Gh(conj Rh Ih))Run Time At0 Here0).
- intros x y Eq(Gx&Rx&Ix).
exact(conj(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(YdM x y bs tx Eq Ix))).
- intros x y Mx Op(Gx&Rx&Ix).
split;[exact(YNf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(YyO x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl&Dm&B&W).
exact(YgKH x y bs pl rows n bo arr tx log builder msg fence first kb
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia)Order Gl Dm B(or_introl W)).
- intros site f args x p ls rt v z Split At Here(Gx&Rx&Ix)En Body Bound.
assert(Keep:(G z/\ R z items) /\(YbW x bs tx ->YbW z bs tx) ->Inv z)
by(intros((A&B) &F);exact(conj A(conj B(F Ix)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDh At))Ev)as Ex.
destruct(YIC h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YfyG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|]].
refine(YgKH x z bs pl rows n bo arr tx log builder msg fence first kb
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia)Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia. }
+apply Keep;destruct(proj2(YgK1 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&_);exact(conj Post Iwarm).
+apply Keep;exact(YgK6 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
+apply Keep;destruct(YgKG input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Below Forest Gh Rh At Here En Body Bound)as(Post&CurIx&_);exact(conj Post CurIx).
Qed.
End QbUe.

Module QbUf.
Import Qb9D QlK QcB QdE.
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

Import extra.
Import Qir QGb QZ6 Qjg QbNW QhF QbT8 QDf QbMb Qw3 QbTC QvS QCG Qqp QbMS QbTa QbNV QbTb QbTi QbU4 QbUa QbTr QbUU QbTU QbUd QbTs QbNE QbUW QDI QbNA Qx2 QbUe QbTD Qiz QaWv Qar QY QT Qah QT7 Qfb QRu QayS QayR Qan QrP QaJ Qap QwN QaC Qawt QdH QQ Q47 Qab Qai Qcg Qaf Qc1 QJ QaV QeI Qac Qag Qaa Q8O QN Qa2 QdB QG Qaz Qby Qd0 Qae QbSv Qad Qcd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YgL8 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->YLv start pl ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YbW s bs tx ->
YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yee=Some(ValWord kb) ->
w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
w2n target+20<=w2n bs ->Ya9 start ws ->w2n pl+64<=w2n ws ->Ycd s ws bs ->Ykl pl bs msg cache ->
YbF s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->
exists L,Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\
Ycd t ws bs/\exists next,YbF t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence L next/\Ykl pl bs msg next/\
(forall base,Yo s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YGW input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YE5;constructor]. }
destruct(YGG start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yee=Some(ValWord kb0)).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
destruct HeadPath as(phead&AtHead).
pose proof(Ykc input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yee=Some(ValWord kb)).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YAA pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
pose proof(Early kb Init)as Kpl.
assert(Away:w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32)by(right;lia).
assert(Below:w2n pl<=w2n ws)by lia.
assert(Forest0:exists beg last,88<=beg/\YsR s ws bs beg last).
{ pose proof(proj1 Prefix)as(_&_&_&_&_&W&_).
destruct Placed as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
exists beg,last;split;[exact Min|].
refine(Yfzy s s ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
destruct Forest0 as(beg&last&Lbeg&Forest).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>Ycd t ws bs/\exists next,YbF t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ygx bs pl bo tx log msg fence items next/\Ykl pl bs msg next/\(forall base,Yo s base ->cache_carry base cache next)).
set(Q:=fun items(x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name YlS ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,YSY x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\Q L t) /\Ya3 t ev rec).
2:{ destruct Result as((L&Rt&Qt) &St).
exists L;exact(conj Rt(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(YgJW Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo
Path Fetch Ms Fr Gap(YcD s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(YoB s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ywj s h ev rec Data Live)as Stack.
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yee=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Fh:YsR h ws bs beg last).
{ change(YsR(Yl h)ws bs beg last);rewrite Eq;exact Forest. }
pose proof(proj2(YgIn h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdM s h bs tx Eq Reads)Position))as BK.
destruct(YgL0 input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Room Away Ptr Cell BK Ch Sep OriginHead InputGap Position O LowFloor Older Above Packet PW
(Yom s h ws bs Eq Placed)Loc Gh Rh(YdM s h bs tx Eq Reads)Eval Good End)
as(Gy&L0&Ry&Py&next&Cy&Sn&Locations&Carry).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yap _ _(proj1 ws_pointer_after_init) (YA,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(Yhb y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold Yo;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Hbase. }
exact(YxQ ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}

assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)
by(change(w2n Yz)with scratchStart in Top;lia).
refine(YgL6 h y ev rec r lower kb bs Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px En Call Bound.
- destruct(proj2(YgK1 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)
as(_&_&c&d&Tables).
exact(Yfyk x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call).
- destruct(YgK2 head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YgK3 h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At)as T.
destruct(YLO x target args p ls rt(Yc2 _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
pose proof(proj2(YgIn h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdM s h bs tx Eq Reads)Position))as BlockKey.
set(c:=set_locals ls(dec_clock x))in*.
exact(YgIv input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Fr(Yqi x c ev rec eq_refl Px)
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(Yif x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- pose proof(proj2(YgIn h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdM s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgKG input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap
(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh At Here En Call Bound)
as(_&_&Stay).
exact(Stay rec Base Bs0 Px).
- pose proof(proj2(YgIn h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdM s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgL7 input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead InputGap
(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh
(YdM s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix).
destruct(YgKt h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At Here En)
as(-> &Addr&KeyArg).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcN x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
destruct(YgIn c bs pl rows n bo arr tx log builder msg fence first target
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)
(proj2(proj1(proj2 Gc))) (YdM x c bs tx eq_refl Ix)Position)as(Phase&Block).
destruct(YgJj input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YCV c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)
as(mid&lastWrite&WidthQuery&KeepQuery&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgJO head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
apply(Yqi fin z ev rec(eq_trans Exit Finish)).
exact(YgJV en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(lia)A K T
(WidthLookup(WidthQuery(YgIw x args ls rt(Yc2 _ _ _ _(proj1 Mh)At)En)))Fr
(Yqi mid en ev rec Frame(KeepQuery ev rec Fr(Yqi x c ev rec eq_refl Px)))Update).
Qed.

Theorem YgL9 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->YLv start pl ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YbW s bs tx ->
YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yee=Some(ValWord kb) ->
w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
w2n target+20<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->G s ->
eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows)Gs Fetch Run.
destruct(YgL8 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items D M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run)
as(L&Rt&Pt&next&Ct&GapT&Lt&_).
exists ws,next,L;exact(conj Work(conj PW(conj Pt(conj Lt(conj Ct(conj GapT Rt)))))).
Qed.
End QbUf.

Module QbUg.
Import QlK QcB QdE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qo3 QbSx Qhl QvS QCG QbNS Qar QT Qan Qxs QaJ QaF QaC Qpd QQ QaL Qai Qcu QJ Qaa QN QG Qaz Qd0.
Import QbT7 Qx2 QtN QgL Qyr Q8O QT7 Qjl QbUf QeI QY.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.



Definition YgLA {F}(s:state 64 F)(bs pl:word 64):=
forall ev,YF s ev ->exists cm target,
w2n pl<=w2n cm/\w2n cm+40<=scratchStart/\
Yj s ev 112=Word cm/\Yj s cm 32=Word target/\w2n target+20<=w2n bs.

Theorem YgLB input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjT x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
w2n YG<=w2n pl ->Ybc start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n(YE bs)+64<=w2n log ->YLv start pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yee=Some(ValWord kb) ->YbW s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YgLA s bs pl ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Reads Older Above Packet Target Layout.
destruct(YWd start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(YuG s ev Buf Arena(Ready ev E))as(H32&_&_&Al&_).
destruct(Target ev E)as(cm&target&PC&Fit&Ptr&Cell&Where).
exact(YgL9 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target D M Base Sys(Yn _ _ _ _ _ _ Path At)Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low
Older Above Packet Reads Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key PC Fit Ptr Cell Where Layout Before Fetch Call).
Qed.
End QbUg.

Module QbUh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qo3 QbSx Qhl QvS QCG QbNS Qar QT Qan Qxs QaJ QaF QaC Qpd QQ QaL Qai Qcu QJ Qaa QN QG Qaz Qd0.
Import QbT7 Qx2 QtN QgL Qyr Q8O QT7 Qjl.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.



Theorem YgLC input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjT x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
w2n YG<=w2n pl ->Ybc start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(YE bs)+64<=w2n log ->YLv start pl ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yee=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
Yg0B s bs tx pl ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target
(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
destruct(YWd start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(YuG s ev Buf Arena(Ready ev E))as(H32&_&_&Al&_).
destruct(Target ev E)as(cm&target&PC&Fit&Ptr&Cell&Where).
assert(K:Yd5 s bs tx target).
{ destruct Where as[LowT|Known];[exact(YdfM s bs pl rows n bo arr tx log _ msg fence first target(proj1 Ix)LowT)|exact Known]. }
pose proof(proj2(YfZ s bs tx target(proj2(proj2(proj1 Ix)))K))as Account.
destruct(YgIm input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys(Yn _ _ _ _ _ _ Path At) (ex_intro _ driver Path)Time U P Sponge Nib Early PL KeyGap After O BA Low
Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key Fit ltac:(right;lia)Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)
as(Rt&Pt&next&Ct&GapT&LocT&_).
exists ws,next,items;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT Rt)))))).
Qed.
End QbUh.

Module QbUi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid Qir QcM QbSN Qo3 QlT Qrf QsA Qar QT QoR Qd1 Qah QIe QU QT7 QaJ QaX Qbe Qap Qb4 Qps QbB Qd5 Qa4 QQ Qwb QaL Qcm Qab QaD Qcu Qcg Qaf QJ Qcd Qac Qse Qb5Q Qaa Q8O QN Qaq QG Qad QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.

Import QbR8 QAt Qw3 Qx2 Qjg QDI Qb4I QaC Qj8 QCs.

Lemma YgLD {F}(start a b:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec(op:word 8):
mapped a ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 a ev rec ->
YeJ a op ->eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,b) ->
(forall k,List.In k Qb4I.rollback_counter_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start b bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros M Fr Low Gap St Price Fetch Body J Before After(ws&item&Ls&Work&PW&Placed&Loc&C&SepL&Rows).
pose proof C as((h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(P&Al&Max&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yo in P;rewrite H in P;injection P;auto).
subst h.
destruct(YFu a b ev rec hp op Price Fetch M Fr Low Gap St H Max Body)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Hb:Yo b hp)by(unfold Yo;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(Yhb a b ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first C Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(Yww a b hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Ls Rows _ J Before After).
constructor;[exact H|exact Hb|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact W]. }
split.
+exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(Yis a b hp hp ws item R(N.le_refl _)_ D B _).
*exact(Yap _ _(proj1 ws_pointer_after_init) (YA,a) (proj1 M)eq_refl _ _ Body).
*intros c len q Seg Fit;apply W.
pose proof(YkU a hp ws item L R c len Seg)as(_&_&End).
unfold YB in Fit;lia.
+split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(YqN a b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
*apply Keys;cbn;tauto.
*apply Keys;cbn;tauto.
*intros q Cell;apply W;exact(Ys0 a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Layout q Cell).
Qed.

Lemma YgLE {F}(start a b:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec(op:word 8):
mapped a ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 a ev rec ->
YpZ(w2n op)=true ->eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,b) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start b bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros M Fr Low Gap St Check Fetch Body.
exact(YgLD start a b bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec op
M Fr Low Gap St(or_introl(YfMg op Check))Fetch Body(YgAr a b op Check M Fetch Body)).
Qed.
End QbUi.

Module QbUj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import QT QU QOc QK4 QaC QoX QQ Qab QJ Qkk QbL0 QajC Qbj QaI Qad2 QN Qaq Qas Qad QeP Qcp Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Theorem YgLF {F} root(start s t:state 64 F)hp log target key n ret owns peers:
mapped start ->reached root start(Yh guestFn_jdel)s ->
Yo s hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
YaP s hp target ->Ya s(strlit "t")(Yx target) ->Ya s(strlit "key")key ->
YcY s hp owns(target::peers) ->
(forall q,List.In q peers ->Yx target<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
owns log YJ ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,Yo t top/\w2n hp<=w2n top/\YcY t top owns(target::peers) /\
(forall b len a,owns b len ->YU b len log YJ ->YB b len a ->
memory t a=memory s a).
Proof.
intros M At H Fit J Cap N Tr T K Group Ne Bounds Log Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(Bounds _ _ Log)as(_&_&Limit).
destruct(YfsW root start s t hp log(Yx target)key n ret
(path_mapped _ _ _ _ M At)H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap T K N At Run)
as[Same|(en&fin&rv&top&Visit&RunD&Frame&Te&Ke&Al&Span&Ge&De&Be&W)].
- exists hp;split;[unfold Yo;rewrite(f_equal snd Same:globals t=globals s);exact H|].
split;[lia|split].
+apply(YkD s t hp hp _ _ Group(N.le_refl _)D B);intros;now rewrite(f_equal fst Same:memory t=memory s).
+intros;now rewrite(f_equal fst Same:memory t=memory s).
- assert(Keep:forall q b len a,List.In q(target::peers) ->YZ q b len ->YB b len a ->
memory en a=memory s a).
{ intros q b len a I Seg Cell.
destruct(proj1 Group q I)as((Base&Width&Wide&Rep) &Away).
pose proof(YcA s hp _ _ _ _ Rep Base Wide b len Seg).
specialize(Away _ _ _ _ Log Seg);apply W;unfold YB,YU in*;lia. }
pose proof(YkD s en hp top _ _ Group(proj1 Span)De Be Keep)as G.
pose proof(proj1(proj1 G target(or_introl eq_refl)))as Ready.
assert(TrE:YaP en top target).
{ apply(YWL en hp top target);[|exact(proj1 Span)].
apply(Yep s en hp target Tr De Be);intros b len a Sg Cell;exact(Keep target b len a(or_introl eq_refl)Sg Cell). }
pose proof(proj1(path_mapped _ _ _ _ M Visit))as Code.
pose proof(YvG en fin target top rv Ready Code Te RunD)as Del.
assert(Out:forall b len a,Yav(fun c k=>c=b/\ k=len)target ->YB b len a ->memory t a=memory en a).
{ intros b len a Away Cell;rewrite(f_equal(@memory 64 _)Frame:memory t=memory fin).
apply Del;intros(c&k&Sg&C);specialize(Away b len c k(conj eq_refl eq_refl)Sg).
unfold YB,YU in*;lia. }
exists top;split.
+unfold Yo;rewrite(f_equal(@globals 64 _)Frame:globals t=globals fin),
(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)Code RunD),Ge,!FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Bad];[reflexivity|exact(False_rect _(Bad eq_refl))].
+split;[exact(proj1 Span)|split].
*apply YeZI.
-- apply(YkD s t hp top owns peers(YwK s hp owns(target::peers)peers(fun q I=>or_intror I)Group) (proj1 Span)D B).
intros q b len a I Seg Cell;rewrite<-(Keep q b len a(or_intror I)Seg Cell).
apply(Out b len a);[|exact Cell].
intros c k d m[-> ->]Sg;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len d m Seg Sg).
-- destruct(Yd5u en fin top target rv Ready(proj2 TrE)Code Te RunD)as(Ct&Lt).
destruct Ready as(Base&Width&Wide&_).
exact(proj1(YhG fin t top target(f_equal(@memory 64 _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)(conj(conj Base(conj Width(conj Wide Ct)))Lt))).
-- exact(proj2(proj1 Group target(or_introl eq_refl))).
-- intros q I E;split;[exact(proj2 Group target q(or_introl eq_refl)(or_intror I)E)|
exact(proj2 Group q target(or_intror I)(or_introl eq_refl)(not_eq_sym E))].
*intros b len a Own Away Cell;transitivity(memory en a).
-- apply(Out b len a);[|exact Cell].
intros c k d m[-> ->]Sg;exact(proj2(proj1 Group target(or_introl eq_refl))b len d m Own Sg).
-- pose proof(Bounds b len Own);apply W;unfold YB,YU in*;lia.
Qed.
End QbUj.

Module QbUk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QbUL Qir Ql7 Qjg QhF QbUj QbTI QbTZ QbNA QEl QY QT Qah QU QK4 QFX QrP QaC QaH QQ Qab QJ Qb9 Qawr Qb94 QaI QaxV QN Qaq Qas QG Qaz QaQ Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Import ListNotations.

Theorem YgLG {F}(start s t:state 64 F)tab ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->
Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
Yan s tx 64 tab ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ycd s ws bs ->YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence L item ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yh guestFn_jdel)s/\evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
Ycd t ws bs/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K Slot(prior& (rn&N&_&D&_& (hp&old&fresh&warm&Lay) &O&Ext&_) &_)Placed Cache Gap RM Cases.
pose proof Lay as(H&Al&Fit&_&_&_&_&_&_&_&_&Tx&_).
destruct D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r&Sr&Tr&_).
assert(Ar:Yx r=tab)by(rewrite(proj2 Slot)in Sr;injection Sr;auto).
subst tab.
destruct(YgKd s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L ws item kb Cache Placed Gap Ext Lay)as(Gr&Bounds).
pose proof(proj2(Ext hp old fresh warm Lay))as Ne.
pose proof(Y3p s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 64 r Lay ltac:(cbn;tauto)Sr Tr)as Ir.
set(active:=(old++fresh)++warm)in*.
set(rest:=YSd r active).
set(owns:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
assert(Log:owns log YJ)by(left;left;left;right;right;right;left;right;split;reflexivity).
assert(Group:YcY s hp owns(r::(L++rest))).
{ apply(YwK s hp owns(L++active));[|exact Gr].
intros q[<-|I];apply List.in_or_app;[right;exact Ir|].
apply List.in_app_or in I as[I|I];[left;exact I|right;exact(proj1(proj1(YrK _ _ _)I))]. }
assert(Diff:forall q,List.In q(L++rest) ->Yx r<>Yx q).
{ intros q I;apply List.in_app_or in I as[I|I];[exact(not_eq_sym(Ne q r I Ir))|exact(not_eq_sym(proj2(proj1(YrK _ _ _)I)))]. }
assert(Post:forall top row,Yo t top ->w2n hp<=w2n top ->Yx row=Yx r ->
YcY t top owns(row::(L++rest)) ->
(forall b len a,owns b len ->YU b len log YJ ->YB b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
Ycd t ws bs/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros top row Pt Grow Id Gt Keep Ws Dom Byte.
assert(Cover:forall m,List.In m active ->exists q,List.In q(row::rest) /\Yx q=Yx m).
{ intros m I;destruct(classic(Yx m=Yx r))as[E|E].
- exists row;split;[left;reflexivity|congruence].
- exists m;split;[right;apply YrK;auto|reflexivity]. }
assert(G:YcY t top owns(L++row::rest)).
{ apply(YwK t top owns(row::(L++rest)));[|exact Gt].
intros q I;apply List.in_app_or in I as[I|[<-|I]];[right;apply List.in_or_app;left;exact I|left;reflexivity|right;apply List.in_or_app;right;exact I]. }
destruct(YgKe s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top L(row::rest)ws item kb L
Lay Cache Placed Gap RM Ws Dom Byte Grow Before After Pt Keep G Cover Ne)as(_&P&C&_);exact(conj P C). }
destruct Cases as[(value&V&At&Run)|(At&Run)].
- assert(Query:YLR s hp r(YE bs)).
{ right;apply(Yf5L s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r Lay Ir).
destruct(YDw _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&AtQ& (_&Val) &Width&_).
change(Yj s tx 64=Word(Yx q))in Val;rewrite Sr in Val;injection Val as A.
assert(Iq:List.In q(L++active))by(apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(E:r=q)by(eapply(Ya7 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(Yau r=52)in Width;lia. }
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgJ5 s t hp log r(YE bs)value ret owns(L++rest)Ms H Fit J Cap Tr Query T K V Group Diff Bounds Log Run)
as(top&row&Pt&_&Grow&Id&_&_&Gt&Keep&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Post top row Pt(proj1 Grow)Id Gt Keep(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_jset,s)(proj1 Ms)eq_refl _ _ Run)Dom Byte).
- destruct(YgLF QG.entry_call start s t hp log r(YE bs)rn ret owns(L++rest)M At H Fit J Cap N Tr T K Group Diff Bounds Log Run)
as(top&Pt&Grow&Gt&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Post top r Pt Grow eq_refl Gt Keep(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_jdel,s)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run)Dom Byte).
Qed.
End QbUk.

Module QbUl.
Import QbMj QaA Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QDI QY QT QU QIz Qvz QrP Qh3 QaC QaH QQ QbMp QiA Qaf Qao QbL6 QJ QaxV QN QG Qaz QaQ QbMr Qay Qamn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Import QbMs QbUk Qjg Qw3 QhF QGb QbNA QaI.
Theorem YgLH {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
let args:=Yfy2::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let P:=fun s=>Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->
Ya u(strlit "k")(YE bs) ->
(forall tab,Yj u tx 64=Word tab ->w2n log+YJ<=w2n tab) ->
P u ->Ycd u ws bs ->YbF u ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence L item ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
Ycd t ws bs/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros args site P M At Kind Before Low After Key Floor Rows Placed Cache Gap Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbC _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2u _ _ _ _ _ Call))). }
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeXU u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfy1 u f Yfy2 rest b ls rt _ C Kind Key En)as K.
destruct(YDw _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&_& (Dom&_) &_).
set(en:=set_locals ls(dec_clock u))in*.
assert(SlotE:Yan en tx 64 tab)by exact(conj Dom Slot).
pose proof(YcN u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(QiA.call_child _ _ _ _ _ _ _ Here En))as Visit.
assert(Back:Ycd z ws bs/\YbF z ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd(empty_locals(set_locals(locals u)z))ws bs/\
YbF(empty_locals(set_locals(locals u)z))ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros(Pz&Cz);split.
- exact(Yom z(empty_locals(set_locals(locals u)z))ws bs eq_refl Pz).
- exact(YcK z(empty_locals(set_locals(locals u)z))ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz). }
apply Back.
refine(YgLG start en z tab v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K SlotE Inp(Yom u en ws bs eq_refl Placed)
(YcK u en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Gap _ _).
- destruct Kind as[->| ->].
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXW)as ->.
destruct(Yfsc false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
destruct(Yfy0 start en z tab val v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M Before Low After Visit Body T K V SlotE(Floor tab Slot)Inp)as((_& (_&_&_&_&_&RM&_) &_) &_);exact RM.
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXX)as ->.
destruct(Yfxy start en z 64 tab(YE bs)v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia)Low Before After Visit Body T K ltac:(cbn;tauto)SlotE Inp(Floor tab Slot))as((_& (_&_&_&_&_&RM&_) &_) &_);exact RM.
- destruct Kind as[->| ->].
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXW)as ->.
destruct(Yfsc false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V);left;exists val;auto.
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXX)as ->.
right;auto.
Qed.
End QbUl.

Module QbUm.
Import Qb8l QbMe QbMt Qb7x Qar QbG Qbs QaA Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbJ Qbg QaB QDI QbMu QbHl QbEg QbMs QdZ QY QT QU QtB QdI QrX QrP QZ Qmy Qzw Qh3 QaC QQ Qa8 Qaw Qab QE9 QiA QJ Qac Qaa QN Qa2 QG Qaz Qby QFg Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Definition beacon_pair_step {F}bs pl rows n bo arr tx log builder msg fence first(s t:state 64 F):Prop:=
forall buf cell dir lower packet last,builder=BuilderKeyBuffer buf ->
w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=lower ->
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet last in
let G:=YC1 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in
G s ->G t.

Import QbUl Qjg QcM QGb QhF Qw3 QbNA Qd5 QaI.
Import alignment.

Lemma YgLI {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:
Ycd x ws bs ->YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yo x hp ->Yo y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->
Ycd y ws bs/\YbF y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P C H Ptr Al Bounds Keys D B Keep.
pose proof C as((h&H0&_&_&Low&Ready) &Apart&KeyBuf&top&old&fresh&warm&Layout&Sep).
pose proof Layout as(Ht&_&_&BT&TF&FM&MF&FH&_).
unfold Yo in H,H0,Ht;rewrite H in H0,Ht;injection H0 as<-;injection Ht as<-.
split.
- apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first C P);intros;apply Keep;lia.
- split.
+exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(Yis x y hp stop ws item Ready(proj1 Bounds) (Keys(strlit "ws")ltac:(discriminate))D B _).
intros base len a R W;apply Keep.
pose proof(YkU x hp ws item Low Ready base len R);unfold YB in W;lia.
+split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(YqN x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds(Keys(strlit "bs")ltac:(discriminate)) (Keys(strlit "ts")ltac:(discriminate))D B _).
intros a Cell;apply Keep;exact(Ys0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.

Theorem YgLJ {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret ws item kb:
let P:=fun s=>Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start Yz4 e ->
Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->
(forall tab,Yj e tx 64=Word tab ->w2n log+YJ<=w2n tab) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
Ycd e ws bs ->YbF e ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence L item ->
evaluate(Yz4,e)=(Some(panSem.Return ret),t) ->
Ycd t ws bs/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P M0 At Order KeyGap After Sk Floor So Rows K88 Kbs Placed Cache Sep Run.
pose proof Order as(Early&_).
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Low:88<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite YEN in Hi;lia).
cbn[Yz4 Yh guestFn_set_transient_storage body]in Run.
destruct(Ywr Yz4 e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh3.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXa)as ->.
destruct(Yjp(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YEU(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbQ 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YEa e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(C2x:YbF x2 ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yfag e x2 ws item kb bs pl rows n bo arr tx log builder msg fence first Cache K88 Kbs Order
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)_);intros;apply W;assumption. }
assert(P2x:Ycd x2 ws bs).
{ apply(Yhb e x2 ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed);intros;apply W;left;lia. }
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite Yq by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,Yj x2 tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab S;apply Floor;unfold Yj in*;rewrite W in S by(right;lia);exact S. }
set(Post:=fun u:state 64 F=>Ycd u ws bs/\YbF u ws item kb bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Eq(Px&Cx);exact(conj(Yom x y ws bs Eq Px)(YcK x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Cx)). }
eapply(Move t2);[reflexivity|].
destruct(YfiN _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(YgLH start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before Low After K2 F2 R2 P2x C2x Sep Ey).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdT(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y8r _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnF in D.
injection D as<-;injection E as<-;apply YeN3;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yab h(n2w 32)));lia. }
set(stop:=Yab h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(Yww x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(F5:forall tab,Yj x5 tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab S;apply F2;unfold Yj in*;rewrite Keep in S by lia;exact S. }
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
assert(P2:Yo x2 h).
{ unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
assert(P5:Yo x5 stop)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(YgLI x2 x5 ws item kb bs pl rows n bo arr tx log builder msg fence first h stop
P2x C2x P2 P5 ltac:(unfold stop,Yab;apply aligned_align)ltac:(lia)RestG(eq_trans D5 D4') (eq_trans B5 B4)Keep)as(P5x&C5x).
exact(YgLH start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before Low After K5 F5 R5 P5x C5x Sep Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QbUm.

Module QbUn.
Import QaA QbG Qcl Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QiV Qeo Qbg QbMy Qxf QOu QDI QbHk QbMv QbHn QbHm QbBf QY QT Qa3 QAT QrP QZ QbF Qap QFs QaF Qh3 QaC QaU Qoo QQ Qa8 QCY Qe8 Qab QdW QiA Qcg QJ Qag QhT Qb4z Qaa QN QvN Qa2 QG QEo Qaz Qby Qad Qae QbMw Qb8l Qb7x QbR Qoy Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QbNQ Qjg QZ6 Qw3 QhF QbNA QbUm QEl QGb.
Local Example tstore_stack_ws:forallb(preserves_key(strlit "ws")7)Y2M=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgLK {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ev rec kb r ws item:
let Q:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let C:=fun x=>Ycd x ws bs/\YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first in
w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Ygx bs pl bo tx log msg fence L item ->C h ->
mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab) ->
Ya3 h ev rec ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
C t.
Proof.
intros Q Cache Kbs KW Sep InitCache M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_&
(hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
assert(Adr:YB tx 72(tx+n2w 64)%w)by(unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfzl bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YB in Cell;change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
set(P:=fun x=>Cache x/\Q x/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x/\(forall a,Yfzl bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\Ya3 x ev rec).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B((Px&Cx) &Rx&PairX&Slot&Current).
split.
{ split.
- apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;now rewrite(f_equal fst E:memory y=memory x).
- refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B _ Cx);
intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
split;[|split].
2:{ refine(Yfy7 h x y bs pl rows n bo arr tx log builder msg fence first PairX(Yfy6 x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));
intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(YhZ x y ev rec E Current)]. }
refine(YyO x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(proj1 Out)].
refine(Y0G(Yh guestFn_op_tstore)h P Move YKl _ M tstore_checked r t
(conj InitCache(conj Rows(conj(Yfy8 h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj(fun _ _=>eq_refl)Live))))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKl in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzb f=true \/f=strlit "charge_gas").
{ unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytg;intros x b ls rt o z At((Px&Cx) &Rx&PairX&Slot&Current)En Body Flow.
destruct(YDi _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
{ split.
- apply(Yhb x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply LowW;change(w2n Yz)with scratchStart in Max;lia.
- refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first x z _ _ D B LowW Cx).
+intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
exact(Ybx _ 7 f((proj1(forallb_forall _ _))tstore_stack_ws f(YA3 f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(Yfy7 h x z bs pl rows n bo arr tx log builder msg fence first PairX(Yfy6 x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(Ybx _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YA3 f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(Yww x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YA3 f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbQ 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At((Px&Cx) &Rx&PairX&Slot&Current)En Body Flow.
destruct(YwS guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
{ split.
- apply(Yhb x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Words;right;pose proof(Yk2 x ws bs item(proj1 Cx)Px);lia.
- refine(Yfag x z ws item kb bs pl rows n bo arr tx log builder msg fence first Cx Low Kbs Order G D B _).
intros;apply Words;assumption. }
split;[exact(YfyD x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+refine(Yfy7 h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;subst builder.
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(Yf4K x z bs pl rows n bo arr tx log buf cell dir msg fence first lower owns kb 32
(path_mapped _ _ _ _ M(Yac _ _ _ _ At))Pair RM ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_introl Kgap)_ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold Ybq;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*apply(Yfzk x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At((Px&Cx) &Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeXj h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
pose proof(Yfzk x z ev rec Fr Current(YfiL x z args b ls rt o C En Body)
(YfiP h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QvN.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXk)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
destruct(Yfy5 start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(QiA.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfzm bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So
(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split.
{ exact(YgLJ start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret ws item kb
M0(reached_child _ _ _ _ _ _ Hit(QiA.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfzm bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So
(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)
Low Kbs(Yom x en ws bs eq_refl Px) (YcK x en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep Body). }
split;[exact Rz|split].
+exact(Yfy7 h x z bs pl rows n bo arr tx log builder msg fence first PairX(Yfy7 x en z bs pl rows n bo arr tx log builder msg fence first(Yfy8 x en bs pl rows n bo arr tx log builder msg fence first eq_refl)PairEn)).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QbUn.

Module QbUo.
Import Qaz QmF Qaq.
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
Import QbMS QDI QbNQ QY QT Qah QT7 QRu QGW QayS QayR QAT QGa Qxs QrP QaJ QZ Qap QayU QwN QaC Qawt QQ Qbm Qab Qai Qcu Qcg Qaf Qc1 QJ Qag Qaa Q8O QN QG QaQ Qee Qayw QbMw QbMv.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.


Import QbUn QGb Qjg QZ6 Qw3 QhF Qx2 Qir QdB Qar.

Theorem YgLL input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n log+YJ<=w2n tx ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya3 s ev rec ->
YbY s tx ->FLOOKUP(globals s)Yee=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yaq=Some(ValWord(n2w 93)) ->
evaluate(YA,s)=(None,t) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lim Live Fields K0s Kpl PL
(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows)Fetch Run.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YGW input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeYB input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YE5;constructor]. }
destruct(YGG start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yee=Some(ValWord kb0)).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as<-;rename K0s into Key.
destruct(YJZ input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Post:=Ycd t ws bs/\YbF t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name YlS ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YSY x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya3 t ev rec).
2:{ destruct Result as(Rt&Qt&St);destruct(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))as(Pt&Ct).
exists ws,cache,items;exact(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Sep Rt)))))). }
refine(Y7P Q KeepQ main sys s t ev rec 93 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRQ h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first ev kb
(YRR h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhZ s h ev rec(f_equal(@Yy _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(Yfzn start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)
as(Ry&Py&Saved&St).
split;[exact Ry|split;[|exact St]].
destruct(YgLK start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r ws cache
ltac:(lia)ltac:(lia)Sep(conj(Yom s h ws bs Eq Placed) (YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix))
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Py0&Cy).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yap _ _(proj1 ws_pointer_after_init) (YA,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(Yhb y t ws bs cache kb pl rows n bo arr tx log builder msg fence first Cy Py0).
intros;apply Words;assert(LimHp:w2n hp<=scratchStart)by exact Top;lia.
-
exact(YxQ ws cache kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End QbUo.

Module QbUp.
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
Import Qb4I Qb8x Qb8m Qb8n QbHr Qxw QrX QOX Qxs QrP QaC Qoy QN Qad Qb95 Qaz.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Definition YgLM(bs log a:word 64):=
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
w2n a+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n a.

Theorem YgLN {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp a,Yo s hp ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->YgLM bs log a ->memory t a=memory s a) ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After G J D B W Rows.
assert(Live:YrL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first).
{ apply(YetJ s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
destruct Rows as(prior& (rn&State) &Bound);exists prior;split;[exists rn,L;exact State|exact Bound]. }
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Max&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(Keep:forall a,Yec5 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;apply(W hp a H).
- exact(Yf4P s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)I).
- exact(YfiZ s bs pl rows n bo arr tx floor log kbuf address builder msg fence first hp a Before After Live H I).
- intros Low High;exact(Yf5M s bs pl rows n bo arr tx log builder msg fence first kbuf a RM Low High ltac:(lia)I). }
assert(Pt:Yo t hp)by(unfold Yo;rewrite G by(cbn;tauto);exact H).
destruct(Yec7 s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A
(conj(N.le_refl _)Max)D B Keep L ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)RM Ext)as((top&old' &fresh' &warm' &New) &Et).
pose proof(Yc0 t hp top Pt(proj1 New))as E;subst top.
refine(Yf4M s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay New(N.le_refl _)After D B _ _ _ Et _ _).
- intros key In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply G;cbn;tauto].
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(Yf5B s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End QbUp.

Module QbUq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QuB QTS QbJ Qo2 Qbd QcF QY QT Qah QaJ QZ Qap QaF Qa9 Qd5 QQ Qbm QeF Qab Qcg Qaf QJ Qoy Qiu QbBo Qbj QN Qaq QG QEo QaQ Qnd Qad QbDb Qbt QaW Qae.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Example dispatch_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.

Import Parameters.

Definition YOB(bs a:word 64):=w2n a<w2n bs+56 \/w2n bs+72<=w2n a.
Theorem YgLO {F}(start s t:state 64 F)ev rec op bs:
mapped start ->reached QG.entry_call start YA s ->YfK4 op=true ->
eval s Yaq=Some(ValWord op) ->YH ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya3 s ev rec ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,YOB bs a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Check Fetch Fr Rec Gap St Bs Lb Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(YfUT s t ev rec _(YOB bs)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(YiO YA s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>YfUL s x ev rec(YOB bs)).
intros z r Run Good.
refine(YdAG YA s P
(fun x y D0 _ _=>YfUM s x y ev rec(YOB bs)D0)YfK3 _ Ms 5 op
(Ya0 s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
apply orb_true_iff in B as[Basic|Action].
- destruct(YDi YA s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Action;subst f.
pose proof(YP _ _(proj1 Ms)_ _ Visit)as C.
assert(Dd:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Look&_);rewrite C in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Dd Look)as(off&_&Of& ->).
set(en:=set_locals ls(dec_clock x))in*.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yke _(YjP 6)(Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en u _ C Body). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
pose proof(YWW en u bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Body)as(G&_).
assert(Keep:forall a,w2n bs+72<=w2n a ->memory u a=memory x a)by(intros a A;exact(proj2(YWW en u bs off a ret Bx Of Bound(or_intror A)Body))).
assert(Field:forall off0,off0<=232 ->Yj u ev off0=Yj x ev off0).
{ intros off0 H;unfold Yj;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(proj2(YWW en u bs off a ret Bx Of Bound A Body))(Wx a A Bnd)).
Qed.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA QuB QTS QbJ Qo2 Qbd QcF QY QT Qah QaJ QZ Qap QaF Qa9 Qd5 QQ Qbm QeF Qab Qcg Qaf QJ Qoy Qiu QbBo Qbj QN Qaq QG QEo QaQ Qnd Qad QbDb Qbt QaW Qae.
Open Scope N_scope.


Lemma YgLP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,YOB bs a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Ygl t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Stop Al Span BG TG Dom Byte Keep.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- assert(Fields:forall row,List.In row(block_rows++[YaF]) ->Yj t bs(record_offset row)=Yj s bs(record_offset row)).
{ intros row In;unfold Yj;apply Keep.
- unfold YOB;rewrite Yq by(pose proof(w2n_lt hp);pose proof(Yiz 56 block_rows eq_refl)as Off;apply in_app_or in In as[Old|[<-|[]]];[specialize(Off row Old);lia|change(record_offset YaF)with 72;lia]).
apply in_app_or in In as[Old|[<-|[]]];[left;pose proof(Yiz 56 block_rows eq_refl row Old);lia|right;change(record_offset YaF)with 72;lia].
- assert(record_offset row<=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yiz 56 block_rows eq_refl row Old);lia|reflexivity]).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+destruct Entry as((D&V) &Width&Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;[right;lia|lia]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;[right;lia|lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkD s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
destruct(proj1 Gr r I)as(Ready&Away).
assert(Pfx:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(YfJz s hp r bs b len Ready Seg(Away _ _ _ _ Pfx Seg)).
destruct Ready as(Base&Width&Wide&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&End).
unfold YB in Word;apply Keep;[right;lia|lia].
Qed.
End QbUq.

Module QbUr.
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
Import Qb4I Qb8x Qb8m Qb8n QbHr Qxw QrX QOX Qxs QrP QaC Qoy QN Qad Qb95 Qaz.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.





Import QbUq Qbj Qd5 QaI QAZ QLV QaA Qaq Qas.

Lemma YgLQ:YRz(n2w 64)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YgLR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder fence first hp group:
YcY s hp(YS bs pl rows n bo arr tx log builder fence first)group ->
(forall a,YOB bs a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
forall r b len a,List.In r group ->YZ r b len ->YB b len a ->memory t a=memory s a.
Proof.
intros Group W r b len a I Seg[Lo Hi].
pose proof(Yf4N s bs pl rows n bo arr tx log builder fence first hp group r b len Group I Seg).
destruct(proj1(proj1 Group r I))as(Base&_&Stride&Ready).
pose proof(YcA s hp _ _ _ _ Ready Base Stride b len Seg).
apply W;[right;lia|lia].
Qed.

Theorem YgLS {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp old fresh warm:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,YOB bs a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Ygl t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After G J Dom Byt W Lay Layt Rows.
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_&_&_&Tx&_&Group&_).
pose proof(proj1 Layt)as Pt.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
pose proof(YgLR s t bs pl rows n bo arr tx log builder fence first hp _ Gr W)as Keep.
refine(Yf4M s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old fresh warm L
Rows Lay Layt(N.le_refl _)After Dom Byt _ _ _ _ _ _).
- intros key In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply G;cbn;tauto].
- intros a[Lo Hi];apply W;[right;lia|lia].
- intros a[Lo Hi];apply W;[right;lia|lia].
- assert(Gt:YcY t hp(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm))
by exact(YkD s t hp hp _ _ Gr(N.le_refl _)Dom Byt Keep).
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Yc0 t hp hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybe t hp x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybe t hp x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yx7 t bs _ hp hp o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yx7 t tx _ hp hp f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yx7 t msg _ hp hp w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
- intros off r I Slot Tr b len a Seg C.
pose proof(Yf5B s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
exact(Keep r b len a(in_or_app _ _ _(or_intror InR))Seg C).
- intros r I b len a Seg C;exact(Keep r b len a(in_or_app _ _ _(or_introl I))Seg C).
Qed.
End QbUr.

Module QbUs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid Qir QcM QbSN Qo3 QlT Qrf QsA Qar QT QoR Qd1 Qah QIe QU QT7 QaJ QaX Qbe Qap Qb4 Qps QbB Qd5 Qa4 QQ Qwb QaL Qcm Qab QaD Qcu Qcg Qaf QJ Qcd Qac Qse Qb5Q Qaa Q8O QN Qaq QG Qad QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.

Import QbR8 QAt Qw3 Qx2 Qjg QDI Qb4I QaC Qj8 QCs.

Import QbUp QEl QbNV QaA QgG Qas Qoy Qme QbUq QbUr QTS.
Lemma YgLT {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec:
mapped start ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 64)) ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
evaluate(YA,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros M0 Site Fetch Fr Lo Gap Stack Call Before After(ws&item&Ls&Work&PW&Placed&Loc&C&SepL&Rows).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(Yk2 s ws bs item(proj1 C)Placed)as(_&Span).
pose proof C as((h&H0&A0&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&_).
assert(h=hp)by(unfold Yo in H,H0;rewrite H in H0;injection H0;auto).
subst h.
change(w2n hp<=scratchStart)in Max.
destruct(YgLO start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)
as(St&G&Mem).
pose proof(YRC s t _ M Fetch YgLQ Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,YOB bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B D;apply Mem;[exact B|lia]).
assert(Pt:Yo t hp)by(unfold Yo;rewrite G by(cbn;tauto);exact H).
pose proof(YgLP s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm
Lay Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W)as Post.
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(Yhb s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first C Placed).
intros;apply W;[left|];lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
exact(YgLS s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Ls hp old fresh warm
Before After G J Dom Byte W Lay Post Rows). }
split.
+exists hp;refine(conj Pt(conj A(conj Cap(conj L _)))).
refine(Yis s t hp hp ws item R(N.le_refl _)_ Dom Byte _).
*exact(Yap _ _(proj1 ws_pointer_after_init) (YA,s) (proj1 M)eq_refl _ _ Call).
*intros c len q Seg Fit;apply W.
-- unfold YB,YOB in*;destruct Seg as[(-> & ->)|Seg];[lia|].
destruct(Loc c len Seg)as[Pair|High];lia.
-- pose proof(YkU s hp ws item L R c len Seg)as(_&_&End).
unfold YB in Fit;lia.
+split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;exact(conj Post Sep).
Qed.
End QbUs.

Module QbUt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid Qir QcM QbSN Qo3 QlT Qrf QsA Qar QT QoR Qd1 Qah QIe QU QT7 QaJ QaX Qbe Qap Qb4 Qps QbB Qd5 Qa4 QQ Qwb QaL Qcm Qab QaD Qcu Qcg Qaf QJ Qcd Qac Qse Qb5Q Qaa Q8O QN Qaq QG Qad QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.

Import QbR8 QAt Qw3 Qx2 Qjg QDI Qb4I QaC Qj8 QCs.

Import QbUp QEl QbNV QaA QgG Qas Qoy Qme Qaz.
Lemma YgLU {F}(start a b:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
mapped a ->w2n pl+64<=w2n bs ->
evaluate(YA,a)=(None,b) ->
(forall k,List.In k Yiy ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
(forall hp q,Yo a hp ->w2n pl<=w2n q ->w2n q+8<=w2n hp ->YgLM bs log q ->memory b q=memory a q) ->
(forall k,List.In k Qb4I.rollback_counter_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start b bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros M PL Body Keys W J Before After(ws&item&Ls&Work&PW&Placed&Loc&C&SepL&Rows).
pose proof C as((h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(P&Al&Max&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yo in P;rewrite H in P;injection P;auto).
subst h.
pose proof(Yk2 a ws bs item(proj1 C)Placed)as(_&Span).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Hb:Yo b hp)by(unfold Yo;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(Yhb a b ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first C Placed).
intros;apply(W hp _ H);unfold YgLM;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(YgLN a b bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Ls Before After Keys J D B _ Rows).
intros top q Ptr I Z S;apply(W top q Ptr);lia||assumption. }
split.
+exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(Yis a b hp hp ws item R(N.le_refl _)_ D B _).
*exact(Yap _ _(proj1 ws_pointer_after_init) (YA,a) (proj1 M)eq_refl _ _ Body).
*intros c len q Seg Fit;apply(W hp q H);
pose proof(YkU a hp ws item L R c len Seg)as(_&_&End);
unfold YB in Fit;unfold YgLM;destruct Seg as[(-> & ->)|Seg];try lia;
destruct(Loc c len Seg)as[Pair|High];lia.
+split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(YqN a b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
*apply Keys;cbn;tauto.
*apply Keys;cbn;tauto.
*intros q Cell;apply(W hp q H).
-- pose proof(YHS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell);lia.
-- exact(Ys0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
-- intros K1 K2.
destruct Cell as[I|[I|[I|(r&c&len&I&Seg&Fq)]]];unfold YB in*;try lia.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Key:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YE bs)64)
by(left;apply QgG.active_key_region).
specialize(Away _ _ c len Key Seg);unfold YU in Away;lia.
Qed.
End QbUt.

Module QbUu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid QbEv QbEu QbDa Q4m Qir QcM Qjg QiF Qrf Qar Qah Qau QT7 QaJ Qmz Qjp Qme Qd5 QQ Qab Qmt Qxa QJ Qcd Qac Q8O QN Qaq QG Qad Qae QcL QdB Qoy.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.


Example dispatch_digit_observer:Ydug YeYT=true.
Proof. vm_compute;reflexivity. Qed.

Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YNU start(Yl x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).


Import ListNotations.
Lemma YgLV(a b:state 64 F):
mapped a ->evaluate(YA,a)=(None,b) ->
(forall k,List.In k YlS ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
(forall kb ws item hp old fresh warm,
FLOOKUP(globals a)Yee=Some(ValWord kb) ->
Ya9 start ws ->
YbF(Yl a)ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YbU(Yl a)hp ws item ->
Ygl(Yl a)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->
forall q,w2n q+8<=w2n hp ->
((exists c len,YnP ws item c len/\YB c len q) \/
Yh9 bs tx msg(List.app(List.app old fresh)warm)q) ->memory b q=memory a q) ->
C a ->C b.
Proof.
intros M Body Keys Keep Cache kb Key.
assert(K:FLOOKUP(globals a)Yee=Some(ValWord kb)).
{ pose proof(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (YA,a) (proj1 M)eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record&Input).
pose proof Input as((h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(P&Al&Max&_).
assert(h=hp)by(change(Yo a h)in H;change(Yo a hp)in P;unfold Yo in H,P;rewrite H in P;injection P;auto).
subst h.
specialize(Keep kb ws item hp old fresh warm K Work Input R Layout).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Hb:Yo b hp)by(unfold Yo;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(Yis(Yl a)(Yl b)hp hp ws item R(N.le_refl _)_ D B _).
+exact(Yap _ _(proj1 ws_pointer_after_init) (YA,a) (proj1 M)eq_refl _ _ Body).
+intros c len q Seg Fit;apply Keep;[|left;exists c,len;auto].
pose proof(YkU(Yl a)hp ws item L R c len Seg)as(_&_&End).
unfold YB in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(YqN(Yl a)(Yl b)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros q Cell;apply Keep;[|now right];exact(Ys0(Yl a)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Layout q Cell).
Qed.


End Cache.

Section Initialized.
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation C:=(fun start x:state 64 HostMemory.HostMemory=>YNU start(Yl x)bs pl rows n bo arr tx log builder msg fence first).
Lemma YgLW input ctxt s0 k s t op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->Ykf op ->
eval s Yaq=Some(ValWord(w2w op)) ->YlU bs pl rows n bo arr tx log builder msg fence first s ->evaluate(YA,s)=(None,t) ->C start s ->C start t.
Proof.
intros D start M Site Check Fetch Warm Call.
destruct Warm as(ev&rec&a&b&Fr&Lo&Gap&St&Tables&_).
destruct(Y5m input ctxt s0 k s D Site)as(block&ws&B&Wk&Fit).
pose proof Tables as(hp&old&fresh&warm&H&Al&Max&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
assert(Keep:(forall key,List.In key Yiy ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory t p=memory s p).
{ destruct Check as[C|C].
+exact(proj2(YfUB input ctxt s0 k s t ev rec _ ws D Site
(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ C)Fetch Fr Lo Gap St Wk Call)).
+exact(proj2(Yfb7 input ctxt s0 k s t ev rec _ ws D Site
(proj1(YfbC _ C))Fetch Fr Lo Gap St Wk Call)). }
destruct Keep as(Keys&Mem).

destruct(Ydui start s YeYT YA M(Yae _ _ _ D)
(YGx _ _ D)dispatch_digit_observer eq_refl Site)as(d&Origin&K&_).
rewrite Wk in K;injection K as<-.
refine(YgLV start bs pl rows n bo arr tx log buf msg fence first s t(path_mapped _ _ _ _ M Site)Call(fun key I=>Keys key(in_or_app _ _ _(or_introl I)))_).
intros kb world item top olds new hot _(_&_& (digits&Ptr&Room) &_)_ Cache Layout q End Cell.
unfold Yo in Ptr,Origin;rewrite Origin in Ptr;injection Ptr as<-.
pose proof Layout as(_&_&Cap&_);change(w2n Yz)with scratchStart in Cap.
apply Mem;[|lia].
destruct Cell as[(c&len&Seg&Cell)|Cell].
- unfold YB in Cell;destruct Seg as[(-> &_)|Seg];[lia|].
destruct Cache as(_&_&_&Before&Ready).
pose proof(YtL _ _ _ Ready _ _ Seg);lia.
- pose proof(YHS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell);lia.
Qed.
End Initialized.
End QbUu.

Module QbUv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbEv QbEu QbDa Q4m QbUu Qb4I QiF QbR QeG Qah Qau QaJ Qmz Qjp QQ Qab Qcu Qcg Qxa QJ Qoy QN QhQ QDR QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.



Local Example dispatch_storage_index:
keeps_key(Yag true)Yhh YA=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YgLX(op:word 8):Ykf op ->YRz(w2w op)=true.
Proof.
unfold w2w;intros[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.

Lemma YgLY input ctxt s0 k s t op pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->Ykf op ->
eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->
YhA start pl ->Ycj s ->
Ycj t/\
(forall key,List.In key Yiy ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\
(forall key,List.In key Qb4I.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n pl<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start M Site Check Fetch Call Low(ev&rec&Fr&Lo&Gap&St).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ydui start s YeYT YA M(Yae _ _ _ D)
(YGx _ _ D)dispatch_digit_observer eq_refl Site)as(ws&Origin&Wk&_).
specialize(Low ws Origin).
assert(Keep:Ya3 t ev rec/\
(forall key,List.In key Yiy ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory t p=memory s p).
{ destruct Check as[C|C].
+exact(YfUB input ctxt s0 k s t ev rec _ ws D Site
(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ C)Fetch Fr Lo Gap St Wk Call).
+exact(Yfb7 input ctxt s0 k s t ev rec _ ws D Site
(proj1(YfbC _ C))Fetch Fr Lo Gap St Wk Call). }
destruct Keep as(Stack&Keys&Mem).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap Stack)))|split;[exact Keys|split]].
- exact(Yap _ _(proj1 system_keeps_builder_globals)(YA,s)(proj1 Ms)dispatch_storage_index _ _ Call).
- split;[exact(YRC s t _ Ms Fetch(YgLX op Check)Call)|].
intros;apply Mem;lia.
Qed.
End QbUv.

Module QbUw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QgG Qid QbUu Qrf Qar Qah QaJ Qaj Qa9 QayU QwN QEe Qme QQ Qbm Qab QJ Qac QN Qaq QG Qaz Qby Qfg QbDb Qae QdB Qoy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.

Import QbMS QDI QbNQ QY QT Qah QT7 QRu QGW QayS QayR QAT QGa Qxs QrP QaJ QZ Qap QayU QwN QaC Qawt QQ Qbm Qab Qai Qcu Qcg Qaf Qc1 QJ Qag Qaa Q8O QN QG QaQ Qee Qayw QbMw QbMv.

Import QbUp Qb4I QCG QbR QDR QeG Qau QaR QEe.
Local Example tload_index:
keeps_key(Yag true)Yhh YA=true.
Proof. vm_compute;reflexivity. Qed.
Local Example tload_counter:YRz(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgLZ input ctxt s0 k sys s t bs pl tx msg fence first owns log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys YA s ->
eval s Yaq=Some(ValWord(n2w 92)) ->evaluate(YA,s)=(None,t) ->
YLv start pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
Y7 s bs tx msg fence first owns ->Ycj s ->
Ycj t/\
(forall key,List.In key Yiy ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\
(forall key,List.In key Qb4I.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n pl<=w2n a ->w2n a+8<=scratchStart ->YgLM bs log a ->memory t a=memory s a.
Proof.
intros D start main M Sys Path Fetch Call KeyFloor PL KeyGap
(hp&old&fresh&warm&Ptr&A&Top&BT&TF&FM&MF&FH&Bs&Ts&_) (ev&rec&Fe&LowR&Gap&St).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Qau.Yae guestAst _ s0 D)as Base.
change(w2n hp<=scratchStart)in Top.
destruct(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(change(w2n Yz)with scratchStart;lia))as(Ok1&Ok2).
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YE5;constructor]. }
destruct(YGG start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yee=Some(ValWord kb)).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
specialize(KeyFloor kb Init).
assert(Sk:forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylp input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6l input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fe LowR Gap St Key Sk ltac:(lia)ltac:(lia)Call)as(Stack&Keys&W).
split;[exists ev,rec;exact(conj Fe(conj LowR(conj Gap Stack)))|split;[exact Keys|split]].
- exact(Yap _ _(proj1 system_keeps_builder_globals)(YA,s)(proj1 Ms)tload_index _ _ Call).
- split;[exact(YRC s t _ Ms Fetch tload_counter Call)|].
intros a X Y Safe;specialize(Safe Ok1 KeyGap);apply W;[unfold YSv;lia|exact Y].
Qed.

Import QiF QbUv QhQ.
Theorem YgLa input ctxt s0 k sys s t(op:word 8)bs pl tx msg fence first owns log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys YA s ->
(Ykf op \/w2n op=92) ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->
YhA start pl ->YLv start pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
Y7 s bs tx msg fence first owns ->Ycj s ->
Ycj t/\
(forall key,List.In key Yiy ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\
(forall key,List.In key Qb4I.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n pl<=w2n a ->w2n a+8<=scratchStart ->YgLM bs log a ->memory t a=memory s a.
Proof.
intros D start main M Sys Path Kind Fetch Call Digits KeyFloor PL KeyGap Tables Stack.
destruct Kind as[Ar|Code].
- destruct(YgLY input ctxt s0 k s t op pl D M(Yn _ _ _ _ _ _ Sys Path)
Ar Fetch Call Digits Stack)as(St&G&I&J&W).
exact(conj St(conj G(conj I(conj J(fun a L H _=>W a L H))))).
- unfold w2w in Fetch;rewrite Code in Fetch.
exact(YgLZ input ctxt s0 k sys s t bs pl tx msg fence first owns log
D M Sys Path Fetch Call KeyFloor PL KeyGap Tables Stack).
Qed.
End QbUw.

Module QbUx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb4I Qi4 Qdg QAy QbR QeG QT Qah Qau Qb3 Qan QaJ Qbe QaF QbM QcO QoC QbB Qa4 QQ QaL Qbm Qab Qai Qcz Qcu QJ QaV Qac Qoy Qaa QN QDR QG QbH4 QEJ Qad Qav Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.






Example memory_route_keys:
keeps_key(Yag true)Yhh YA=true/\
keeps_key(Yag false)Yhh YA=true/\
keeps_key(strlit "bal_accounts")Yhh YA=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YgLb {F}(s:state 64 F)v:
Ymr s v ->YRz(n2w v)=true.
Proof.
intros[->|[([->|[->|[->| ->]]] &_)|[->|[([|] & ->)|([->| ->] &_)]]]];vm_compute;reflexivity.
Qed.
End QbUx.

Module QbUy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qo3 QbSx Qhl QvS QCG QbNS Qar QT Qan Qxs QaJ QaF QaC Qpd QQ QaL Qai Qcu QJ Qaa QN QG Qaz Qd0.
Import QbT7 Qx2 QtN QgL Qyr Q8O QT7 Qjl QbUf QeI QY.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.



Import QbUt QbUw QbUx Qi4 Qb4I QiF QhQ QaA QaI QoC Qoy QbR QEJ Qah QeG Qad Qab QAy Qae.
Theorem YgLc input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjT x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
w2n YG<=w2n pl ->YhA start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n(YE bs)+64<=w2n log ->YLv start pl ->
eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->
((Ykf op \/w2n op=92) \/Ymr s(w2n op)) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding(Ix& (child&r&a&b&Fr&Lo&Gap&St&Links) &_)
Sponge Digits PL B After KeyGap Early Fetch Call Kind Layout.
destruct(YWd start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(Yn _ _ _ _ _ _ Path At)as Visit.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 Ix))as Tables.
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Max&_).
destruct Kind as[Ar|Mem].
- destruct(YgLa input ctxt s0 k sys s t op bs pl tx msg fence first
(YS bs pl rows n bo arr tx log builder fence first)log D M Sys Visit Ar Fetch Call Digits Early PL KeyGap Tables
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Lo(conj Gap(proj1(proj1 X))))))))as(_&Keys&_&J&W).
refine(YgLU start s t bs pl rows n bo arr tx log buf address msg fence first lo kb Ms PL Call Keys _ J B After Layout).
intros h q H L Upper Safe;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(W q L(N.le_trans _ _ _ Upper Max)Safe).
- destruct(YgFf input ctxt s0 k s t(w2n op)ev rec hp D Site Mem(YRP start s M Base Site)
Ms Arena(proj1 X)Buf Fetch Fr Lo Gap Ptr Max Call)as(_&Keys&W).
refine(YgLU start s t bs pl rows n bo arr tx log buf address msg fence first lo kb Ms PL Call _ _
(YRC s t _ Ms Fetch(YgLb s(w2n op)Mem)Call)B After Layout).
+destruct memory_route_keys as(KT&KF&KA).
intros key I;apply List.in_app_iff in I as[I|[<-|[<-|[]]]].
*exact(Keys key I).
*exact(Yap _ _(proj1 accounts_key_preserved)(YA,s)(proj1 Ms)KA _ _ Call).
*exact(Yap _ _(proj1 system_account_index_name)(YA,s)(proj1 Ms)KF _ _ Call).
+intros h q H L Upper Safe;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
apply W;lia.
Qed.
End QbUy.

Module QbUz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb4I QMM QbR8 QbR7 Qa3 QeZ Qf4 QCs QaJ Qap QaF QaU QtZ QQ Qbm Qb43 QaE Qcu Qcg Qac QN Qi5 Qat.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import ListNotations.



Lemma YgLd {F}(s t:state 64 F)ev rec(op:word 8):
mapped s ->YH ev ->Ya3 s ev rec ->
YeJ s op ->eval s Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,s)=(None,t) ->
forall key,List.In key Qb4I.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fr St[StaticPrice|Case]Fetch Call.
{ pose proof Call as Run.
destruct StaticPrice as[Static|[Push|[Swap|[Data|[([|] &E)|([|] &E)]]]]].
{ exact(YgAo s t _ 3 M Fetch Static Run). }
{ exact(YRC s t _ M Fetch(YgAq _ Push)Run). }
all:apply(YRC s t _ M Fetch);[apply Yetb;unfold YFl,YKz in*;lia|exact Run].
}
intros key In.
assert(Keep:forall z r,evaluate(dispatcher,Ya0 s(w2w op))=(r,z) ->Yaf r ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Run Good.
destruct Case as[Early|(e&Active&Short)].
{ now rewrite(f_equal(@globals 64 F)(Yfg4 s z op r Early M Run Good):globals z=globals s). }
unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
set(en:=Ya0 s(w2w op))in*.
set(Q:=fun x:state 64 F=>Ya3 x ev rec/\globals x=globals s).
assert(Act:Q z).
{ refine(Yesi ev rec Q(fun x H=>proj1 H)_ _ en z(w2w op)r Short eq_refl M Fr
(conj St eq_refl)Run Good).
- intros x y E(C&G);exact(conj(YhZ x y ev rec E C)(eq_trans(f_equal snd E)G)).
- intros site x f args cost Price Mx Frame Here p ls rt res y(C&G)Entry Body End.
pose proof(Yesj x site x ev rec f args cost Price Mx Frame Here p ls rt res y
(conj C(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Entry Body End)as Post.
exact(conj(proj1 Post)(eq_trans(proj1(Y1q x ev f args cost p ls rt res y Price Mx Fr(proj1 C)Entry Body End))G)). }
now rewrite(proj2 Act). }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(w2w op)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Keep z _ Run Logic.I).
- pose proof(YQ _(Ya0 s(w2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
change(FLOOKUP(globals(Yl t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _(Keep z _ Run eq_refl)).
exact(YbG key _(Ybx key 6)Ymy
ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)entry u _(proj1 Mz)Body).
Qed.
End QbUz.

Module QbV0.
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
Import QbMR Q9L Ql7 Qjg QhF Qw3 QT QU Qan QsN QnT Qai Qaf QJ Qcd Qaa QaI QN Qaq QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YgLe input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ya9 start ws ->w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd s ws bs ->Ycd t ws bs.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YEF s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
intro Placed.
apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yam s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
destruct(ProofBatch0089.QbMR.tracked_account ws input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(Yfwv ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)
as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
intros a L U0;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold YB;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in Low;lia.
Qed.
End QbV0.

Module QbV1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbV0 QbEq QbMR QGb QZ6 Qjg QhF Qw3 QY QT Qke Qan Qaj Qn5 QgL QaU QqH QdH QdX Qyr QQ Qa8 QbP Qfv Qab Qai QJ QaV Qcd Qaa QN QkE QbEs QG QEo Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.


Theorem YgLf input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n Yz<=w2n target/\w2n target+20<=dimword 64) \/
forall en,reached body h(Yh guestFn_get_account)en ->Yd5 en bs tx target) ->
Ya9 start ws ->
let P:=fun s=>Ycd s ws bs/\YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ rj_inv h ev rec tail l bs tx msg fence first s/\
Yet s bs pl rows n bo arr tx log builder msg fence first/\
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(Yfav body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Placed&Cc&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yom x y ws bs F Placed)|].
split;[exact(YcK x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
exact(conj(Yji x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(YjU x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(Yil x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Placed&Cc&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split.
{ apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Placed).
destruct(Ys5 stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&_&Keep).
pose proof Cc as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yz)with scratchStart in Max;lia. }
split;[exact(Yfwz ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
exact(conj(Ytc x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(YqG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(proj2(Ysc stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Placed&Cc&J&Ix&L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeV en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yd5 en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(YdfM en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(YfZ en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split;[exact(YgLe input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc Placed)|].
split;[exact(Yfwx input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc)|].
split.
+exact(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+exact(Yfas input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End QbV1.

Module QbV2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qir QGb QZ6 Qjg QhF Qw3 QbV1 QY QT Qah QU Qke QeZ Qan QaJ Qap Qaj Qn5 QgL QaU QqH QdH QdX QQ Qa8 QbP Qbm Qfv Qab Qai QaE Qcg QJ Qcd Qac Qag Qoy Qiu Qaa QN QGL QG Qat Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.



Theorem YgLg {F} root(start s t:state 64 F)op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first:
List.In op YAT ->reached root start YA s ->
eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
let C:=fun x:state 64 F=>Ycd x ws bs/\YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first in
let Q:=fun x=>Ya3 x ev rec/\C x in
(forall h y r,reached root start(Yh(YtW op))h ->
Yl h=Yl s ->evaluate(Yh(YtW op),h)=(r,y) ->Yaf r ->Q y) ->
evaluate(YA,s)=(None,t) ->C t.
Proof.
intros Byte Site Fetch M Fr Lo Gap C Q Body Call.
pose proof(YiO root start s t _(proj1 M)Site Fetch Call)as At.
set(en:=Ya0 s(n2w op))in*.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }

assert(Post:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y Eq(St&K);split.
- exact(YhZ x y ev rec(f_equal(@Yy F)Eq)St).
- destruct K as(P&K);split;[exact(Yom x y ws bs Eq P)|].
exact(YcK x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq K). }
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw root start en z op _ _ ret(YFI op Byte)(YFH op Byte)(proj1 M)Hop At Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exact(Post y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv root start en z op _ _ exn(YFI op Byte)(YFH op Byte)(proj1 M)Hop At Run)
as(h&y&Visit&Eq&Eval&Fin).
exact(Post y z Fin(Body h y _ Visit Eq Eval eq_refl)). }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w op)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Post z(set_locals(locals s)z)eq_refl(Transfer z _ Run Logic.I))).
- pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Post z entry eq_refl(Transfer z _ Run eq_refl))as((Ev&Cur&Empty&_) &Placed&Cache).
destruct(Ytt entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
split.
{ apply(Yom u t ws bs End).
apply(Yhb entry u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Words;change(w2n Yz)with scratchStart in Max;lia. }
refine(YcK u t ws item kb bs pl rows n bo arr tx log builder msg fence first End _).
refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first entry u _ _ D B _ Cache).
+intros key I;apply Keys;apply in_or_app;now left.
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
+intros q Bound;apply Words;lia.
Qed.

Theorem YgLh input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
(forall h,reached main sys body h ->Yl h=Yl s ->w2n target+20<=w2n bs \/(w2n Yz<=w2n target/\w2n target+20<=dimword 64) \/
forall en,reached body h(Yh guestFn_get_account)en ->Yd5 en bs tx target) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yaq=Some(ValWord(n2w 71)) ->
evaluate(YA,s)=(None,t) ->
Ya9 start ws ->Ycd s ws bs ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd t ws bs/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call Work Placed Input.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.

refine(YgLg main sys s t 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(YjU s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yil s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as(_&Lh).
pose proof(YcK s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
destruct(Yji s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
destruct(YgLf input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb
D Sys Site U V Time Floor Order N Lim Ch Th(TK h Site Eq)Work
(conj(Yom s h ws bs Eq Placed)(conj Ch0(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh))))Run Good)as(Py&Cy&Jy&_).
exact(conj(proj1(proj1(proj1 Jy)))(conj Py Cy)).
Qed.
End QbV2.

Module QbV3.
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
Import Qjl QaA Qb8i QT QU Qb8n QAZ QsF Qan QSs QsN QnT Qai Qaf QJ QaI QN Qaq QG Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Theorem YgLi input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yue s bs pl rows n bo arr tx log builder msg fence first L ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\
Yue t bs pl rows n bo arr tx log builder msg fence first L/\
frozen(YF5(YS bs pl rows n bo arr tx log builder fence first)L)bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(Yf43 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YF5(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run)
as(Post&Own&Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&_&Lim&_).
destruct(Yfa2 s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(stop&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf44 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf4O s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold YB in Cell;lia.
Qed.
End QbV3.

Module QbV4.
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
Import QbV3 Qb8m QT Qa3 QU Qb8n QrX Qan QrP QSs QaC QkU QsN QnT Qai Qg7 Qaf QJ QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.



Lemma YgLj {F}(s t:state 64 F)r:
panSem.code s=Yi ->evaluate(Yh guestFn_get_account,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbG _ _(@YmP F key) (Yh guestFn_get_account)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.

Theorem YgLk input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Yo s hp ->Yf4L s t tx hp ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
destruct(YgLi input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L
D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop&old' &fresh' &warm' &New) &Et&Keep).
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc0 s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_&_&Lim&BT&_&_&_&_&Bs&Ts&_).
pose proof New as(Pt&_&_&_&_&_&_&_&Bs' &Ts' &_).
destruct(Yfa2 s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next&Ptr&Grow&_).
pose proof(Yc0 t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf4M s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(YgLj s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold YB in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold YB in Cell;lia|].
exists log,YJ;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf4O s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold YB in Cell;lia.
Qed.
End QbV4.

Module QbV5.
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
Import Qjl QbV4 QbTc QbMa QT QU Qan QrP Qaj QaC QOd QQ QbT QsN QnT Q47 Qab Qai QJ Qaa Qbj QaI QMy QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Theorem YgLl input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YfxS bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YLL input ctxt initial k(Yh guestFn_get_account)s s t ret
(YfxS bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(YfxU bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(YfxT bs pl rows n bo arr tx log builder msg fence first s u v A
(YfxU bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YH0 u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(YfxT bs pl rows n bo arr tx log builder msg fence first s u v A
(YfxW bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(YfxT bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(YgJY bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _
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
exact(YfxW bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YU7 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.

Theorem YgLm input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(YgLl input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_&_&_&_&Keep).
destruct RM as(hp&_&_&_&H&_).
exact(YgLk input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp
D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H(Keep hp H)).
Qed.
End QbV5.

Module QbV6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbEq QbV5 QDI QY QT Qke Qan QrP Qaj Qn5 QaC QgL QaU QqH QdH QdX Qyr QQ Qa8 QbP Qfv Qab Qai QJ QaV Qaa QN QkE QbEs QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem YgLn input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo rows0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n Yz<=w2n target/\w2n target+20<=dimword 64) \/
forall en,reached body h(Yh guestFn_get_account)en ->Yd5 en bs tx target) ->
let P:=fun s=>Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo rows0/\rj_inv h ev rec tail l bs tx msg fence first s/\
Yet s bs pl rows n bo arr tx log builder msg fence first/\
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(Yfav body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Rows&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(YcN x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo rows0 Before After F Rows)|].
exact(conj(Yji x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(YjU x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(Yil x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Rows&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yfg9 stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo rows0 Check Mx Fr St Call Flow Before After Rows)|].
exact(conj(Ytc x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(YqG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(proj2(Ysc stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Rows&J&Ix&L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeV en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yd5 en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(YdfM en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(YfZ en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split.
{ exact(YgLm input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo rows0
D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor Before After target Kp Kb Key Rows). }
split.
+exact(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+exact(Yfas input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End QbV6.

Module QbV7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QbMS QbV6 QDI QY QT Qan QrP QaJ Qaj QaC QgL QqH QdH QQ Qa8 QbP Qfv Qab Qai QJ Qac Qaa QN QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem YgLo input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
(forall h,reached main sys body h ->Yl h=Yl s ->w2n target+20<=w2n bs \/(w2n Yz<=w2n target/\w2n target+20<=dimword 64) \/
forall en,reached body h(Yh guestFn_get_account)en ->Yd5 en bs tx target) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w 71)) ->
evaluate(YA,s)=(None,t) ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Lo J Ix L Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
refine(Yfx3 main sys s t root stack ev rec tail 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items(or_introl eq_refl)At Fetch Ms N Lo Before After _ Call).
intros h y r Site Eq Run Good.
destruct(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) & (_&Lh) &Ih).
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
destruct(YgLn input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items
D Sys Site U V Time Floor Order Before After N Lim Ch Th(TK h Site Eq)
(conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh)))Run Good)as(By&Jy&_).
exact(conj By(proj1(proj1(proj1 Jy)))).
Qed.
End QbV7.

Module QbV8.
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
Import Qo3 QbSx Qi4 Qhl QbV2 QbV7 Qx2 Qar QT Qan QaJ QaF QwN QaC Qpd QQ QaL Qbm Qai QJ Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Theorem YgLp input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 71)) ->
evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->
w2n bs+80<=w2n log ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
selfbalance_ready s bs tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time Funding Floor Fetch Call After Before Joint Ready
(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live).
destruct(YWd start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Funding)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfr input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(Ready ev E)as(cm&target&Lim&Msg&Tgt&TK).
destruct(YgLh input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak ws item kb
D Root Site U P Time Floor Order N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work Placed Prefix)as(Pt&Ct).
exists ws,item,L0;refine(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Gap0 _)))))).
exact(YgLo input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0
D Root Site U P Time Floor Order Before After N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Live Fetch Call).
Qed.
End QbV8.

Module QbV9.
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
Import Qeb QaA Qb8i Qb8x Qb8m Qa3 QU QsF QrX QrP QaC QkU Qr2 QQ QR1 Qg7 Qb8A QN Qaq Qas QaQ QaW.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Lemma YgLq {F}(s t:state 64 F)r:
panSem.code s=Yi ->evaluate(YdX 40 "k",s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbG _ _(@YmP F key) (YdX 40 "k")
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.



Lemma YgLr {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L buf:
mapped s ->w2n log+YJ<=w2n tx ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
YfO s tx buf ->
Ya s(strlit "k")buf ->evaluate(YdX 40 "k",s)=(None,t) ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows(hp&item&H&Slot&Row&Size&Older)K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf43 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YF5(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
destruct(Yf5d s t bs pl rows n bo arr tx log builder msg fence first O spec "k" buf item hp
Tables BsR TxR MsgR Member Slot H Row ltac:(left;left;rewrite Size;lia)M K Run)
as(Own& (stop&target&Ptr& (Grow&_) &_) &Keep).
pose proof(Yf59 s t bs tx msg fence first O hp spec "k" buf Tables Member M K Run
(or_intror(or_intror(or_introl eq_refl)))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf44 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc0 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yc0 t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf4M s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+exact(Yf2P t stop _ O _(fun b len Own=>or_introl Own)Gr).
+intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(YgLq s t _(proj1 M)Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YJ a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
End QbV9.

Module QbVA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb Qbg QaB QbV9 QOu QDI QbMu QT QU Qbf QdI QrP Qbh QMt QaC Qr2 QQ QcI Qaw Qab QbD Qag Q5k Q0d QN Qaz Qam Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Theorem get_code_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ret:
let buf:=YE bs in
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->YfO s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(_& (_&_&_&_&_& (hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YyO s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After _ Prefix).
exact(conj(f_equal snd Data)(conj D(conj B(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:Ybw en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{ refine(YyO s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before))))). }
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
pose proof(YEa entry z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Lo Hi After Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around
(YcN en entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Pre))as Ck.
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
pose proof(YgLr u mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items buf Mu After(YcN z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Ck)Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(YyO mid t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After _ Imid).
exact(conj(f_equal snd All)(conj D(conj B(fun c _=>f_equal(fun m=>m c)(f_equal fst All))))).
Qed.
End QbVA.

Module QbVB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QwP QjA QbVA QbV5 QDI Qar QT QU QbHM QbHN Qan QrP Qaj QaC QgL Qr2 QQ QbT Qa8 Qab Qai QJ QeI Qgr Qac Qaa QaI QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YgLs input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Ybw ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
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
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target)by(left;exact(conj High Fit)).
destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YgLm input ctxt s0 k en z v1 lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge Before After target Kp Kb Kaddr
(YcN ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Prefix))as CacheZ.
destruct(YfgR input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfO u1 tx(YE bs))by exact(Yi3 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(YcN last1 ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft1).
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
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfO en2 tx(YE bs))by exact(Yi3 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(get_code_rows en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(YcN z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)
C2(proj1 Order)Gap After Me2 Sk Body2)as Cache2.
apply(YcN last2 last1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(YcN u2 last2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Final(YcN z2 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Cache2)).
Qed.
End QbVB.

Module QbVC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QbVB QbHO QT QU Qan QrP QZ QaC Qa8 QbP Qai Qcg QJ QaV QN QG Qaz Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Theorem YgLt input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
Y8 en ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
Ya3 z ev rec/\Ybw z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Gap After Rows.
pose proof B as(N&_&_& (R&Cache&Idx) &_).
destruct(YaM _ _ _ N)as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

split.
- destruct(Yfga input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa&ak&_&_& (Stack&_) &_);exact Stack.
- pose proof(YaO _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YgLs input ctxt s0 k sys en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge Gap After Rows R Cache Idx Order Key Hi Fit Run).
Qed.
End QbVC.

Module QbVD.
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
Import QmG QaB QjA QDI QbHK QbN3 Qar QY QT QU QDr QrP QcA QZ Qap QaF QaC QQ QbP Qbm Qbn Qac Qbz Qbo Qmc QN Qas Qc0 QhR Qad Qcp Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Lemma warm_address_rows {F}(s t:state 64 F)ev r hp addr ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->
YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit Before After Init.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
apply(YcN fin t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After(eq_trans EndFrame Inner)).
exact(YfyO en fin bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items r hp addr(n2w 1)rv Men After
(YcN s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Init) (or_introl S152)
(YhG s en hp r eq_refl eq_refl eq_refl Row)Hp(or_intror(conj High Fit))eq_refl eq_refl eq_refl SetCall).
Qed.

Lemma YgLu {F}(s t:state 64 F)ev r hp addr c ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->
YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit Before After Init.
change(evaluate(Seq(If YI2 YYA panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(If YI2 YYA panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(YcN u t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YI2 eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc1 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(YcN fin u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Inner).
exact(warm_address_rows en fin ev r hp addr rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Fr M Ev S168(YhG s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall S152 High Fit Before After(YcN s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact Init.
Qed.

Lemma YgLv {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck floor kbuf address lo items:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YDU ck,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros M(N&Ix&LF&LH)Addr C E Before After Init.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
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
apply(YcN z t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft).
exact(YgLu en z ev a hp(ev+n2w 240)%w c rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Fr M Act S168
(YhG s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
Before After(YcN s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Init)).
Qed.
End QbVD.

Module QbVE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qeo QjA QXV QbHP QbV5 QOu QDI QbVD QbHK Qar Qe2 QT QU Qke Qnk Qau Qan QrP QZ QcH Qaj Qn5 QaC QgL QaU Qbq QqH QdX QQ QbT Qa8 QbP QeF Qab Qai Qcg QJ QeI Qaa QN QkE QG Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Theorem YgLw input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq Yxz(panLang.DecCall(if ext then strlit "code" else strlit "a")(YPX ext)(YwD ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
(Yef(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
let Rows:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(ext=true ->forall en z v aa ak,
reached main sys(YAW ext)en ->Y8 en ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YAW ext,en)=(Some(panSem.Return v),z) ->
Rows en ->Ya3 z ev rec/\Rows z) ->
Rows h ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Before After Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfgD _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(YyO h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Init)|apply(YcN l1 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F1)].
pose proof(YyO h u1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep1 Init)as Rows1.
destruct(YfgG _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(YcN l2 l1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F2).
pose proof(YyO u1 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep2 Rows1)as Rows2.
destruct(YfgE _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(YyO u2 l2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Rows2)|apply(YcN l3 l2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F3)].
pose proof(YyO u2 u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Yfg9 chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3). }
pose proof(Yfg9 chg u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start Yxz u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "c")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof(YgLv u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")floor kbuf address lo items M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(YwD ext)=Some([(strlit "addr",One)],(YAW ext,YPX ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(YwD ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhN(YwD ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YcN last l3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft).
pose proof(Yji u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YAW ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(YcN u5 en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Rows5).
assert(HZ:Ya3 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:Yd5 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
exact(YgLm input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge Before After _ Kp Kb Kaddr RowsE). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Yfg9 T u6 last ev rec 3 r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Ct(path_mapped _ _ _ _ Ms Next)Fr
(YhZ z u6 ev rec eq_refl(proj1 HZ))Tail Lf Before After
(YcN z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl(proj2 HZ))).
Qed.
End QbVE.

Module QbVF.
Import QbVC QVE Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QbVE QbHP QbMS QbSC QDI QT Qan QrP QaJ Qaj QaC QqH QdH QQ Qa8 QbP Qbm Qfv Qab Qai QJ QaV Qaa QN QGL QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.

Theorem YgLx input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Before After KeyGap Init Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YAT)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(Yfx3 main sys s t root stack ev rec tail op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Byte At Fetch Ms N Lo Before After _ Call).
intros h y r Site Eq Run Good.
destruct(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(Yfgc input ctxt s0 k _ YCl Yj1 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YyA Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yfgc input ctxt s0 k _ hash_tail Yj1 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YyA Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yfgc input ctxt s0 k _ size_tail YBo true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty). }
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split;[|exact(proj1 Ly)].
destruct Kind as[->|[->| ->]].
- exact(YgLw input ctxt s0 k _ YCl Yj1 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_balance_shape(proj1 account_tails_checked)YyA Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- exact(YgLw input ctxt s0 k _ hash_tail Yj1 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodehash_shape(proj2 account_tails_checked)YyA Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- refine(YgLw input ctxt s0 k _ size_tail YBo true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YgLt input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' floor kbuf address lo items
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Rows).
Qed.
End QbVF.

Module QbVG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo Qbg QhY QjA QbN6 QGb QZ6 Qjg Q1K QMM Qar QJs QY QT QU Qke QZ Qap QaF QbM QaU QqH QSW Qyx Q0Z QQ QWE QbP QbF3 QQZ Qfv Qab Qii QjR Qqn Qel QJ Qac Qag Qkw QN Qas Qd8 QD8 Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Section Operands.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma YgLy(s:state 64 F)ev f args cost p ls rt r z:
YrE f=Some cost ->mapped s ->YH ev ->YF s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
C s ->C z.
Proof.
intros Price M Fr Ev Entry Run Flow Cache.
destruct(Y1q s ev f args cost p ls rt r z Price M Fr Ev Entry Run Flow)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first s z _ _ D B _ Cache).
- intros k _;now rewrite Keys.
- now rewrite Keys.
- intros a Small;apply Words;destruct Fr as(Lo&Hi&_);split;[|lia].
intros E;rewrite E in Small;rewrite Yq in Small by(change(dimword 64)with 18446744073709551616;change scratchEnd with 2965299200 in Hi;lia);lia.
Qed.
Lemma YgLz body(start s t o:state 64 F)root stack ev rec tail l a b key sh q r:
C s ->mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\C t/\meter_cells s t ev \/
exists u last v,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
C u/\meter_cells s u ev/\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,v) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Cache Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yh0 body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Se:YcH(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx&Cx&Ox).
destruct(YfIp body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz&Cz).
destruct(Yj7 body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(YgLy s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0 Cache)as Cpost.
assert(Cells:meter_cells s z ev).
{ apply(YfgC s z ev Fr);exact(proj2(Y1q s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left].
2:{ split;[|split;[exact(YcK z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cpost)|];intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)].
destruct Entry as(vs&A&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)YE2 Look)as Eb;subst bd.
pose proof(YOG(set_locals ls(dec_clock s))z tag ex(proj1 Ms)Body)as Mem.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
apply(Yf6 o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(Y4z o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B
(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|split;[exact(YcK z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|exact(conj(YfbN s u key _[]ev 1 Price Ms Fr(proj1(proj1 LF))Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(Yji z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma YgM0 body(start s t o:state 64 F)root stack ev rec tail l a b key sh es q r:
C s ->mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\C t/\meter_cells s t ev \/
exists u last w,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
C u/\meter_cells s u ev/\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Cache Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y4z o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
assert(Cpost:C z).
{ refine(reader_invocation body start C(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Cache Entry Body Fl0).
intros x y;exact(YfyS x y ws item kb bs pl rows n bo arr tx log builder msg fence first). }
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start(fun u=>meter_cells s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;unfold Yj;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Yf6 o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[exact(YcK z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cpost)|];intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaeb _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
destruct(YBi s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yad s ev ->Yad u ev).
{ apply(Yen s z ev);unfold Yy;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:YxA s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YRl _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(Yf6 o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(YcK z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma YgM1 body(start s t o:state 64 F)root stack ev rec tail l a b key sh f es q r:
arithmetic_reader 5 f=true ->
C s ->mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yaf r ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\C t/\meter_cells s t ev \/
exists u last w,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
C u/\meter_cells s u ev/\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ar Cache Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y4z o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
assert(Cpost:C z).
{ refine(reader_invocation body start C f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Cache Entry Body Fl0).
intros x y;exact(YfyS x y ws item kb bs pl rows n bo arr tx log builder msg fence first). }
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start(fun u=>meter_cells s u ev)f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;unfold Yj;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Yf6 o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[exact(YcK z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cpost)|];intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)]].
set(u:=set_var key v(set_locals(locals s)z))in*.
destruct(YBi s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yad s ev ->Yad u ev).
{ apply(Yen s z ev);unfold Yy;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:YxA s u key f es)
by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YRl _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(Yf6 o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(YcK z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma YgM2 body(start s t o:state 64 F)root stack ev rec tail l a b key sh es q r:
C s ->mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->
exists u last,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
C u/\meter_cells s u ev/\(Yad s ev ->Yad u ev) /\Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Cache Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(YgLy s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0 Cache)as Cpost.
assert(Cells:meter_cells s z ev).
{ apply(YfgC s z ev Fr);exact(proj2(Y1q s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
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
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Yji s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YfYU(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|split;[exact(YcK z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|split;[exact(YfbN s u key _ es ev 0 Price Ms Fr(proj1(proj1 LF))Bind)|];split;[exact(Yffv s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(Yji z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End Operands.
End QbVG.

Module Q1S.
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
Import Qeo QbN6 QbVG Ql7 QGb QZ6 Qjg QhF QMM Qw3 Qar Qe2 QY QT QU QZ Qap QaF QaU Qbq QQ QgD QeF QQZ QR1 Qcg QJ Qac Qag QN Qaq Qas QEo QaQ QuD Qad Qa5 Qcp Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Definition Yoh {F}(x:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:=
Ycd x ws bs/\YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first.

Lemma Yrd {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
Yl y=Yl x ->
Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yoh y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E(P&C);exact(conj(Yom x y ws bs E P)
(YcK x y ws item kb bs pl rows n bo arr tx log builder msg fence first E C)).
Qed.

Lemma YgM3 {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yoh y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B(P&C);split.
- apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first C P).
intros;now rewrite(f_equal fst E:memory y=memory x).
- exact(YfyS x y ws item kb bs pl rows n bo arr tx log builder msg fence first E D B C).
Qed.

Theorem YgM4 {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YJF(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yoh t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(Placed&P)Member Field Row H Al Lim Sup M T K V Run.
pose proof(YEF s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf5c s t bs pl rows n bo arr tx log builder msg fence first O o row r hp key value ret
Tables BsR TxR MsgR Member Field Row H Al Lim Sup M T K V Run)
as(stop&target&Ptr& (Grow&Cap) &_&_&_&Post&Keep).
split.
- apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first P Placed).
pose proof(proj1 P)as(_&_&_&_&Low&_).
intros a L U;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;right;right;right;right;right;split;reflexivity.
+unfold YB;change(w2n(n2w 88:word 64))with 88;change sourceBase with 2701131776 in Low;lia.
- exact(Yfww s t ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret P Member Field Row H Al Lim Sup M T K V Run).
Qed.

Section Operands.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma YgM5(s:state 64 F)ev f args cost p ls rt r z:
YrE f=Some cost ->mapped s ->YH ev ->YF s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
C s ->C z.
Proof.
intros Price M Fr Ev Entry Run Flow(Placed&Cache);split.
2:{ exact(YgLy ws item kb bs pl rows n bo arr tx log builder msg fence first s ev f args cost p ls rt r z Price M Fr Ev Entry Run Flow Cache). }
apply(Yhb s z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n Yz)with scratchStart in Max.
intros a _ Bound;apply(proj2(Y1q s ev f args cost p ls rt r z Price M Fr Ev Entry Run Flow)).
destruct Fr as(Lo&Hi&_);split;[|lia].
intros E;rewrite E in Bound;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;change scratchEnd with 2965299200 in Hi;lia);lia.
Qed.

Lemma YgM6 stmt(s t:state 64 F)ev rec fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->
Ya3 s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->C s ->C t.
Proof.
intros Check M Fr St Run Flow(Placed&Cache);split.
2:{ exact(Yfwz ws item kb bs pl rows n bo arr tx log builder msg fence first stmt s t ev rec fuel r Check M Fr St Run Flow Cache). }
apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
destruct(Ys5 stmt s t ev rec fuel r Check M Fr St Run Flow)as(_&_&Keep).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yz)with scratchStart in Max;lia.
Qed.
End Operands.
End Q1S.

Module QbVH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmG QaB QjA Ql7 QGb Qjg QbHK Qar QY QT QU QcA QZ Qap QQ QgD QbP Qbn Qac Qbz Qbo Qmc QN Qas QaQ Qc0 QhR Qad Qcp Q63 Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import alignment.
Theorem YgM7 {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first ws item kb hp r addr ret:
YH ev ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
Yau r=20 ->w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Row H Al Lim Bytes Hi Fit C M Ev S168 S152 Addr Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Size:w2n addr+Yau r<=dimword 64)by(now rewrite Bytes).
pose proof(Yfww en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
(YcK s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C)
(or_introl eq_refl)S152(YhG s en hp r eq_refl eq_refl eq_refl Row)H Al Lim
(or_intror(conj Hi Size))M eq_refl eq_refl eq_refl SetCall)as Cf.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
exact(YcK fin t ws item kb bs pl rows n bo arr tx log builder msg fence first FrT Cf).
Qed.

 
Theorem YgM8 {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first ws item kb hp r addr c ret:
YH ev ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
Yau r=20 ->w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Row H Al Lim Bytes Hi Fit C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If YI2 YYA panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(panLang.If YI2 YYA panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(YcK u t ws item kb bs pl rows n bo arr tx log builder msg fence first EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YI2 eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc1 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YgM7 en fin ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp r addr rv Fr
(YhG s en hp r eq_refl eq_refl eq_refl Row)H Al Lim Bytes Hi Fit
(YcK s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C)M Ev S168 S152 eq_refl WCall)as Cf.
exact(YcK fin u ws item kb bs pl rows n bo arr tx log builder msg fence first Inner Cf).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact C.
Qed.

 
Lemma YgM9 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck ws item kb:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YDU ck,s)=(None,t) ->YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(N&Ix&LF&LH)C Addr Cw E.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct(Yc1 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,Cw;rewrite Addr,Cw in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(YgM8 en z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a(ev+n2w 240)%w c rv Fr
(YhG s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit
(YcK s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C)M Act S168 S152 eq_refl eq_refl Body)as Cz.
exact(YcK z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cz).
Qed.
End QbVH.

Module QbVI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo Qbg QhY QjA QbN6 QGb QZ6 Qjg Q1K QMM Qar QJs QY QT QU Qke QZ Qap QaF QbM QaU QqH QSW Qyx Q0Z QQ QWE QbP QbF3 QQZ Qfv Qab Qii QjR Qqn Qel QJ Qac Qag Qkw QN Qas Qd8 QD8 Qam Q1S.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Section Operands.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma YgMA body(start s t o:state 64 F)root stack ev rec tail l a b key sh q r:
C s ->mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\C t/\meter_cells s t ev \/
exists u last v,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
C u/\meter_cells s u ev/\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,v) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Cache Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yh0 body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Se:YcH(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx&Cx&Ox).
destruct(YfIp body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz&Cz).
destruct(Yj7 body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(YgM5 ws item kb bs pl rows n bo arr tx log builder msg fence first s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0 Cache)as Cpost.
assert(Cells:meter_cells s z ev).
{ apply(YfgC s z ev Fr);exact(proj2(Y1q s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left].
2:{ split;[|split;[exact(Yrd z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cpost)|];intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)].
destruct Entry as(vs&A&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)YE2 Look)as Eb;subst bd.
pose proof(YOG(set_locals ls(dec_clock s))z tag ex(proj1 Ms)Body)as Mem.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
apply(Yf6 o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(Y4z o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B
(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|split;[exact(Yrd z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|exact(conj(YfbN s u key _[]ev 1 Price Ms Fr(proj1(proj1 LF))Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(Yji z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma YgMB body(start s t o:state 64 F)root stack ev rec tail l a b key sh es q r:
C s ->mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\C t/\meter_cells s t ev \/
exists u last w,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
C u/\meter_cells s u ev/\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Cache Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y4z o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
assert(Cpost:C z).
{ refine(reader_invocation body start C(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Cache Entry Body Fl0).
intros x y;exact(YgM3 x y ws item kb bs pl rows n bo arr tx log builder msg fence first). }
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start(fun u=>meter_cells s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;unfold Yj;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Yf6 o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[exact(Yrd z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cpost)|];intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaeb _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
destruct(YBi s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yad s ev ->Yad u ev).
{ apply(Yen s z ev);unfold Yy;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:YxA s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YRl _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(Yf6 o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(Yrd z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma YgMC body(start s t o:state 64 F)root stack ev rec tail l a b key sh f es q r:
arithmetic_reader 5 f=true ->
C s ->mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yaf r ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\C t/\meter_cells s t ev \/
exists u last w,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
C u/\meter_cells s u ev/\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ar Cache Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y4z o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
assert(Cpost:C z).
{ refine(reader_invocation body start C f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Cache Entry Body Fl0).
intros x y;exact(YgM3 x y ws item kb bs pl rows n bo arr tx log builder msg fence first). }
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start(fun u=>meter_cells s u ev)f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;unfold Yj;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Yf6 o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[exact(Yrd z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cpost)|];intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)]].
set(u:=set_var key v(set_locals(locals s)z))in*.
destruct(YBi s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yad s ev ->Yad u ev).
{ apply(Yen s z ev);unfold Yy;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:YxA s u key f es)
by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YRl _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(Yf6 o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(Yrd z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma YgMD body(start s t o:state 64 F)root stack ev rec tail l a b key sh es q r:
C s ->mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->
exists u last,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
C u/\meter_cells s u ev/\(Yad s ev ->Yad u ev) /\Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Cache Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(YgM5 ws item kb bs pl rows n bo arr tx log builder msg fence first s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0 Cache)as Cpost.
assert(Cells:meter_cells s z ev).
{ apply(YfgC s z ev Fr);exact(proj2(Y1q s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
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
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Yji s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YfYU(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|split;[exact(Yrd z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|split;[exact(YfbN s u key _ es ev 0 Price Ms Fr(proj1(proj1 LF))Bind)|];split;[exact(Yffv s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(Yji z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End Operands.
End QbVI.

Module QbVJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmG QaB QjA Ql7 QGb Qjg QbHK Qar QY QT QU QcA QZ Qap QQ QgD QbP Qbn Qac Qbz Qbo Qmc QN Qas QaQ Qc0 QhR Qad Qcp Q63 Qae Q1S.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import alignment.
Theorem YgME {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first ws item kb hp r addr ret:
YH ev ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
Yau r=20 ->w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->
Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yoh t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Row H Al Lim Bytes Hi Fit C M Ev S168 S152 Addr Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Size:w2n addr+Yau r<=dimword 64)by(now rewrite Bytes).
pose proof(YgM4 en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
(Yrd s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C)
(or_introl eq_refl)S152(YhG s en hp r eq_refl eq_refl eq_refl Row)H Al Lim
(or_intror(conj Hi Size))M eq_refl eq_refl eq_refl SetCall)as Cf.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
exact(Yrd fin t ws item kb bs pl rows n bo arr tx log builder msg fence first FrT Cf).
Qed.

 
Theorem YgMF {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first ws item kb hp r addr c ret:
YH ev ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
Yau r=20 ->w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->
Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Yoh t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Row H Al Lim Bytes Hi Fit C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If YI2 YYA panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(panLang.If YI2 YYA panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(Yrd u t ws item kb bs pl rows n bo arr tx log builder msg fence first EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YI2 eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc1 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YgME en fin ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp r addr rv Fr
(YhG s en hp r eq_refl eq_refl eq_refl Row)H Al Lim Bytes Hi Fit
(Yrd s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C)M Ev S168 S152 eq_refl WCall)as Cf.
exact(Yrd fin u ws item kb bs pl rows n bo arr tx log builder msg fence first Inner Cf).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact C.
Qed.

 
Lemma YgMG {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck ws item kb:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YDU ck,s)=(None,t) ->Yoh t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(N&Ix&LF&LH)C Addr Cw E.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct(Yc1 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,Cw;rewrite Addr,Cw in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(YgMF en z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a(ev+n2w 240)%w c rv Fr
(YhG s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit
(Yrd s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C)M Act S168 S152 eq_refl eq_refl Body)as Cz.
exact(Yrd z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cz).
Qed.
End QbVJ.

Module QbVK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qeo QjA QbEq QbHP QbMR QbVH QbVG QGb QZ6 Qjg QbHO QbHK Qar Qe2 QT QU Qke Qnk Qau Qan QZ QcH Qaj Qn5 QgL QaU Qbq QqH QdX QQ QbT Qa8 QbP QeF Qab Qai Qcg QJ Qcd QeI Qac Qag Qaa QN QkE QG Qav Qae Q1S QbVI QbVJ QbV0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Theorem YgMH input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq Yxz(panLang.DecCall(if ext then strlit "code" else strlit "a")(YPX ext)(YwD ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
(Yef(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->Yoh h ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall en z v,ext=true ->reached main sys(YAW ext)en ->
evaluate(YAW ext,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
Y8 en ->Ya en(strlit "addr")(ev+n2w 240)%w ->
(exists aa ak,Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en) ->Yoh en ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yoh z ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ya3 t ev rec/\Yoh t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Work C0 Ext Run Good Low.
assert(Move:forall x y:state 64 HostMemory.HostMemory,Yl y=Yl x ->
Ya3 x ev rec/\Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ya3 y ev rec/\Yoh y ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros x y Eq(St&C);exact(conj(YhZ x y ev rec(f_equal(@Yy _)Eq)St)
(Yrd x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq C)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YgMA ws item kb bs pl rows n bo arr tx log builder msg fence first _ h h t h root stack ev rec tail l a b _ _ _ r C0 Ms S0 Bh Run Good)
as[(Done&Saved&_)|(u1&l1&_&S1&M1&B1&C1&_&_&_&R1&F1)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l1 t F1)].
destruct(YgMD ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u1 l1 h root stack ev rec tail l a b _ _ _ _ r C1 Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&C2&_&_&A2&_&R2&F2);apply(Move l2 l1 F2).
destruct(YgMB ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u2 l2 h root stack ev rec tail l a b _ _ _ _ r C2 Ms S2 B2 R2 Good)
as[(Done&Saved&_)|(u3&l3&c&S3&M3&B3&C3cache&_&_&Loc3&R3&F3)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l3 l2 F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ split;[exact(proj1(YqG chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Lf))|].
exact(YgM6 ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf C3cache). }
pose proof(YgM6 ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I C3cache)as C4cache.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start Yxz u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "c")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgMG u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")ws item kb
M4(conj N(conj I4(conj LF4(proj2 IS4))))C4cache A4 C4 E5)as C5.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&_&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(YwD ext)=Some([(strlit "addr",One)],(YAW ext,YPX ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(YwD ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhN(YwD ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Move last l3 Ft).
pose proof(Yji u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YAW ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
pose proof(Yrd u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Cz:Yoh z ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ destruct ext.
- exact(Ext en z v eq_refl Site Body ltac:(lia)Arena5 Kaddr(ex_intro _ aa(ex_intro _ ak Ben))Cen).
- assert(Key:Yd5 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
split.
+exact(YgLe input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Body ltac:(lia)Work Sponge _ Kp Kb Kaddr(proj2 Cen) (proj1 Cen)).
+exact(Yfwx input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Body ltac:(lia)Work Sponge _ Kp Kb Kaddr(proj2 Cen)). }
assert(Post:exists a1 b1,Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(Yfga input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:Yd5 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
destruct Ben as(_&_& (_&Len) &Hen).
destruct(Yfas input ctxt s0 k sys en z(ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(YaM _ _ _ N)as((_&Gap&_) &_);lia)Body)as(Hz&Lz).
pose proof(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1&b1&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(Yf6 h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz)as B6.
pose proof(proj1(proj1(proj2(proj2 B6))))as St6.
split.
- exact(proj1(proj1(proj2(proj2(YO1 h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct M6 B6 Tail Lf))))).
- exact(YgM6 ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf
(Yrd z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)).
Qed.
End QbVK.

Module QbVL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QaA Qbg QaB Ql7 QcM QGb QZ6 Qjg QY QT QU Qbf QdI Qbh QMt Qr2 Qd5 QQ QcI Qa8 QgD Qbc Qaw Qab QbD Qac Qag Q5k Q0d QN Qaq Qas Qaz QaQ Qad Qam QaW Qcp Qae Q1S Qw3 QbN6.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Lemma YgMI {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
YdH x y(w2n(YE bs))52 ->
Yoh y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(Placed&C)Order G D B W;split.
- apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a L U;apply W;destruct Order;lia.
- exact(QbN6.Y2t x y ws item kb bs pl rows n bo arr tx log builder msg fence first C Order G D B W).
Qed.

Lemma YgMJ {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first buf:
Yoh s ws row kb bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
mapped s ->Ya s(strlit "k")buf ->evaluate(YdX 40 "k",s)=(None,t) ->
Yoh t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix(hp&item&Ptr&Slot&Row&Size&Older)M K Run.
pose proof(proj2 Prefix)as(_&_&_&h&old&fresh&warm& (H&Al&Limit&_&_&_&_&_&_&TG&_) &_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Yk9 s t 40 "k" tx(Yx item)buf(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx 40=Word(Yx item))
by(change(Yj(Yl en)tx 40=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
refine(Yrd fin t ws row kb bs pl rows n bo arr tx log builder msg fence first Exit _).
refine(YgM4 en fin ws row kb bs pl rows n bo arr tx log builder msg fence first transaction_fields(Build_record_table 40 52 56 8)item hp buf(n2w 1)ret
(Yrd s en ws row kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Member Field(Yh3 s en hp item Entry Row)Pe Al Limit _ Me T Key V Body).
left;left;rewrite Size;lia.
Qed.
Theorem YgMK {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
Yoh s ws row kb bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
Yoh t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
pose proof(proj2 Prefix)as(_&_&_&hp&_&_&_& (Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_) &_).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YgM3 s t ws row kb bs pl rows n bo arr tx log builder msg fence first Data D B Prefix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YgM3 s en ws row kb bs pl rows n bo arr tx log builder msg fence first Before De Be Prefix)as Pre.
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
pose proof(YgMI entry z ws row kb bs pl rows n bo arr tx log builder msg fence first(Yrd en entry ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre)
(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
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
pose proof(YgMJ u mid ws row kb bs pl rows n bo arr tx log builder msg fence first buf(Yrd z u ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Ck)Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YgM3 mid t ws row kb bs pl rows n bo arr tx log builder msg fence first All D B Imid).
Qed.
End QbVL.

Module QbVM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QwP QjA QbMR QbN6 QGb Qjg Qar QT QU QbHM QbHN Qan Qaj QgL Qr2 QQ QbT Qa8 Qab Qai QJ Qcd QeI Qgr Qac Qaa QaI QN QG Qaz Qam Qae Q1S QbVL QbV0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YgML input ctxt s0 k sys ex ef v lower ws row kb bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
Ya9 start ws ->Yoh ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Yoh ef ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Work Prefix RM C Idx Order Addr High Fit Run.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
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
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target)by(left;exact(conj High Fit)).
destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Get:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ eapply Qaa.Yn;[exact Visit|rewrite Sh;exact In]. }
assert(CacheZ:Yoh z ws row kb bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(Yrd ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)as Cen.
split.
- exact(YgLe input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia)Work Sponge target Kp Kb Kaddr(proj2 Cen)(proj1 Cen)).
- exact(Yfwx input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia)Work Sponge target Kp Kb Kaddr(proj2 Cen)). }
destruct(YfgR input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfO u1 tx(YE bs))by exact(Yi3 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yrd last1 ef ws row kb bs pl rows n bo arr tx log builder msg fence first Ft1).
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
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfO en2 tx(YE bs))by exact(Yi3 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YgMK en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2(Yrd z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
apply(Yrd last2 last1 ws row kb bs pl rows n bo arr tx log builder msg fence first Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Yrd u2 last2 ws row kb bs pl rows n bo arr tx log builder msg fence first Final(Yrd z2 u2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache2)).
Qed.
End QbVM.

Module QbVN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA Q1S QbVK QbVM QbV2 QbSC QT Qke QVE Qan QaJ QZ Qaj Qn5 QqH QdH QdX QQ Qa8 QbP Qbm Qfv Qab Qai QJ QaV Qcd Qaa QN QGL QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Theorem YgMM input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->
Ya9 start ws ->Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yoh t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call Work Input.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YAT)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(YgLg main sys s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
Byte At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(YjU s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yil s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(Yrd s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
destruct(Yji s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Ty:lower<=clock y).
{ pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct Kind as[->|[->| ->]].
- exact(YgMH input ctxt s0 k _ YCl Yj1 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_balance_shape(proj1 account_tails_checked)YyA Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 ltac:(intros en z v E;discriminate E)Run Good Ty).
- exact(YgMH input ctxt s0 k _ hash_tail Yj1 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_extcodehash_shape(proj2 account_tails_checked)YyA Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 ltac:(intros en z v E;discriminate E)Run Good Ty).
- refine(YgMH input ctxt s0 k _ size_tail YBo true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 _ Run Good Ty).
intros en z v _ AtCode Body Low _ Addr(aa&ak&_&_&_& (RM&CacheCode&Idx) &_)CacheEn.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(YgML input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
(ev+n2w 240)%w D Sys AtCode U V Low Floor Work CacheEn RM CacheCode Idx Order Addr Hi Fit Body).
Qed.
End QbVN.

Module QbVO.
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
Import QbVF QbVN Qo3 QbSx Qhl Qx2 Qar QT Qan QaJ QaF QwN QaC Qpd QQ QaL Qbm Qai QJ Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Theorem YgMN input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->
w2n bs+80<=w2n log ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
w2n(YE bs)+64<=w2n log ->(op=49 \/op=63 \/op=59) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time Funding Floor Fetch Call After Before Joint KeyGap Kind
(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live).
destruct(YWd start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Funding)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfr input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YgMM input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work(conj Placed Prefix))as(Pt&Ct).
exists ws,item,L0;refine(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Gap0 _)))))).
exact(YgLx input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo L0
D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Before After KeyGap Live Fetch Call).
Qed.
End QbVO.

Module QbVP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg QjA QbVG QGb Qjg QbHQ Q1K Qar QY QU QbM QaU QQ QJ Qac QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem YgMO {F}(h t:state 64 F)q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ws item kb:
YbF h ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped h ->Yad h ev ->Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->Yaf r ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first/\meter_cells h t ev \/
exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\YbF u ws item kb bs pl rows n bo arr tx log builder msg fence first/\meter_cells h u ev/\
Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros C0 Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=>Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first/\meter_cells h t ev \/
exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\YbF u ws item kb bs pl rows n bo arr tx log builder msg fence first/\meter_cells h u ev/\
Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\
evaluate(q,u)=(r,last) /\Yl t=Yl last).
change(Post t).
assert(Back:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Frame[(Fin&Saved&K)|(u&last&c&A&M&Buf&I&Saved&K&D&C&E&Eq)].
- left;split;[exact(Yf6 h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[exact(YcK x y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Saved)|].
intros i Off;unfold Yj;rewrite(f_equal(@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj Saved(conj K(conj D(conj C(conj E(eq_trans Frame Eq)))))))))). }
assert(G0:meter_cells h h ev)by(intros i I;reflexivity).
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YgLz ws item kb bs pl rows n bo arr tx log builder msg fence first _ h h t h root stack ev rec tail l a b _ _ _ r C0 Ms S0 Bh Run Good)
as[(Done&Saved&K)|(u1&l1&v1&S1&M1&B1&C1&K1&Keep1&L1&R1&F1)];[left;exact(conj Done(conj Saved(YAK h h _ ev G0 K)))|].
apply(Back _ _ F1).
pose proof(YAK h h u1 ev G0 K1)as G1.
pose proof(Keep1 Buf0)as Buf1.
destruct(YgM2 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u1 l1 h root stack ev rec tail l a b _ _ _ _ r C1 Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&C2&K2&Keep2&A2&_&R2&F2).
apply(Back _ _ F2).
pose proof(YAK h u1 u2 ev G1 K2)as G2.
pose proof(Keep2 Buf1)as Buf2.
destruct(YgLz ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u2 l2 h root stack ev rec tail l a b _ _ _ r C2 Ms S2 B2 R2 Good)
as[(Done&Saved&K)|(u3&l3&v3&S3&M3&B3&C3&K3&Keep3&L3&R3&F3)];[left;exact(conj Done(conj Saved(YAK h u2 _ ev G2 K)))|].
apply(Back _ _ F3).
pose proof(YAK h u2 u3 ev G2 K3)as G3.
pose proof(Keep3 Buf2)as Buf3.
destruct(YgLz ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u3 l3 h root stack ev rec tail l a b _ _ _ r C3 Ms S3 B3 R3 Good)
as[(Done&Saved&K)|(u4&l4&v4&S4&M4&B4&C4&K4&Keep4&L4&R4&F4)];[left;exact(conj Done(conj Saved(YAK h u3 _ ev G3 K)))|].
apply(Back _ _ F4).
pose proof(YAK h u3 u4 ev G3 K4)as G4.
pose proof(Keep4 Buf3)as Buf4.
destruct(YgLz ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u4 l4 h root stack ev rec tail l a b _ _ _ r C4 Ms S4 B4 R4 Good)
as[(Done&Saved&K)|(u5&l5&v5&S5&M5&B5&C5&K5&Keep5&L5&R5&F5)];[left;exact(conj Done(conj Saved(YAK h u4 _ ev G4 K)))|].
apply(Back _ _ F5).
pose proof(YAK h u4 u5 ev G4 K5)as G5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YgM1 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u5 l5 h root stack ev rec tail l a b _ _(strlit "sat_word")_ _ r Ar6 C5 Ms S5 B5 R5 Good)
as[(Done&Saved&K)|(u6&l6&v6&S6&M6&B6&C6&K6&Keep6&L6&R6&F6)];[left;exact(conj Done(conj Saved(YAK h u5 _ ev G5 K)))|].
apply(Back _ _ F6).
pose proof(YAK h u5 u6 ev G5 K6)as G6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YgM1 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u6 l6 h root stack ev rec tail l a b _ _(strlit "words_of")_ _ r Ar7 C6 Ms S6 B6 R6 Good)
as[(Done&Saved&K)|(u7&l7&v7&S7&M7&B7&C7&K7&Keep7&L7&R7&F7)];[left;exact(conj Done(conj Saved(YAK h u6 _ ev G6 K)))|].
apply(Back _ _ F7).
pose proof(YAK h u6 u7 ev G6 K7)as G7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YgM1 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u7 l7 h root stack ev rec tail l a b _ _(strlit "extend_memory_cost1")_ _ r Ar8 C7 Ms S7 B7 R7 Good)
as[(Done&Saved&K)|(u8&l8&v8&S8&M8&B8&C8&K8&Keep8&L8&R8&F8)];[left;exact(conj Done(conj Saved(YAK h u7 _ ev G7 K)))|].
apply(Back _ _ F8).
pose proof(YAK h u7 u8 ev G7 K8)as G8.
pose proof(Keep8 Buf7)as Buf8.
destruct(YgM0 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u8 l8 h root stack ev rec tail l a b _ _ _ _ r C8 Ms S8 B8 R8 Good)
as[(Done&Saved&K)|(u9&l9&v9&S9&M9&B9&C9&K9&Keep9&L9&R9&F9)];[left;exact(conj Done(conj Saved(YAK h u8 _ ev G8 K)))|].
apply(Back _ _ F9).
pose proof(YAK h u8 u9 ev G8 K9)as G9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YgM1 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u9 l9 h root stack ev rec tail l a b _ _(strlit "add_sat")_ _ r Ar10 C9 Ms S9 B9 R9 Good)
as[(Done&Saved&K)|(u10&l10&v10&S10&M10&B10&C10&K10&Keep10&L10&R10&F10)];[left;exact(conj Done(conj Saved(YAK h u9 _ ev G9 K)))|].
apply(Back _ _ F10).
pose proof(YAK h u9 u10 ev G9 K10)as G10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact C10|];split;[exact G10|]]]]].
split.
- unfold Ya in*.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End QbVP.

Module QbVQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QbHP QbVH QbVP QGb QZ6 Qjg QZq Qxf QMa QbHK Qpm Qar Qe2 QY QU Qau Qff QcH QbM Qaj Qn5 QaU Qbq QqH QdX QQ QbT QbP QeF Qab Qai QJ Qac Qag Qbo Qaa QN QG Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem YgMP input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YbF h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first/\(Ydy h ev ->YhB h t ev rec) \/
YzL(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YbF u ws item kb bs pl rows n bo arr tx log builder msg fence first/\(Ydy h ev ->YhB h u ev rec) /\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Cache Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:Ydy h ev ->YhB h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(YgMO h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb Cache Ms Buf Bh Run0 Good)
as[(Done&Saved&K)|(u3&l3&c&S3&M3&Buf3&B3&Cache3&K3&A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact Saved|intro Al;exact(YpN h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
assert(G3:Ydy h ev ->YhB h u3 ev rec)
by(intro Al;exact(YpN h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yef(effect_function YtO 2)Ye8=true)by(vm_compute;reflexivity).
assert(Ch:Yef(effect_function YcH 2)Ye8=true/\
keeps_local(strlit "addr")Ye8=true/\keeps_local(strlit "acc")Ye8=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(YcK l3 t ws item kb bs pl rows n bo arr tx log builder msg fence first F3(Yfwz ws item kb bs pl rows n bo arr tx log builder msg fence first Ye8 u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Cache3)). }
intro Al;apply(YmL h l3 t ev rec(f_equal(@Yy _)F3)).
exact(YF7 h u3 l3 ev rec(G3 Al)(YC9 Ye8 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Yf6 h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YO1 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye8 2 _ Cc M3 B3 E Lf). }
pose proof(Yfwz ws item kb bs pl rows n bo arr tx log builder msg fence first Ye8 u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Cache3)as Cache4.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first Ye8 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfh0 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGw u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgM9 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")ws item kb
M4(conj N(conj I4(conj LF4(proj2 IS4))))Cache4 A4 C4 E5)as Cache5.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ysl Ye8 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Yc1 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGw,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Cache5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(YpN h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YF7 h u3 u4 ev rec(G3 Al)(YC9 Ye8 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End QbVQ.

Module QbVR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA Qir QZ6 Qjg Qah Qh2 QbM Qx6 QQ QbP Qi7 QJ QN QdB QG Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Lemma YgMQ {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ws item kb:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "extend_memory")args Yc9 ls rt ->
evaluate(Yc9,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first x t K _ Dom Be _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yc9,u) (proj1 M)eq_refl _ _ Body).
- intros addr Bound;apply Low;change(w2n Yz)with scratchStart;lia.
Qed.
End QbVR.

Module QbVS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QwP QjA QbMR QbN6 QGb Qjg Qar QT QU QbHM QbHN Qan Qaj QgL Qr2 QQ QbT Qa8 Qab Qai QJ Qcd QeI Qgr Qac Qaa QaI QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YgMR input ctxt s0 k sys ex ef v lower ws row kb bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
Ya9 start ws ->YbF ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
YbF ef ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Work Prefix RM C Idx Order Addr High Fit Run.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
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
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target)by(left;exact(conj High Fit)).
destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Get:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ eapply Qaa.Yn;[exact Visit|rewrite Sh;exact In]. }
pose proof(Yfwx input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia)Work Sponge target Kp Kb Kaddr
(YcK ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix))as CacheZ.
destruct(YfgR input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfO u1 tx(YE bs))by exact(Yi3 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(YcK last1 ef ws row kb bs pl rows n bo arr tx log builder msg fence first Ft1).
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
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfO en2 tx(YE bs))by exact(Yi3 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YfyU en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2(YcK z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
apply(YcK last2 last1 ws row kb bs pl rows n bo arr tx log builder msg fence first Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(YcK u2 last2 ws row kb bs pl rows n bo arr tx log builder msg fence first Final(YcK z2 u2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache2)).
Qed.
End QbVS.

Module QbVT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QbVQ QbVR QbVS QGb Qjg QZq QbHV QbSD QbHO Qxf QMa Qar QT QU Qnk Qh2 Qan Qff QZ QbM Qaj Qx6 QaU QQ Qa8 QbP Qab Qai QJ QaV Qcd Qac Qag Qbo Qaa QN QbGO QG Qd8 Qam Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem YgMS input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->YbF h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first/\(Ydy h ev ->YhB h t ev rec) \/
YzL fb h ev(strlit "warm_after_charge") /\YzL fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h YzO u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YbF u ws item kb bs pl rows n bo arr tx log builder msg fence first/\(Ydy h ev ->YhB h u ev rec) /\
evaluate(YzO,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Work Cache Run Good Low.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgMP input ctxt s0 k YxD h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Root Buf Bh U P Cache Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&CacheX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold YxD in S,Rx.
destruct(YkM _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y87 x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBx x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc1 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgMQ start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ws item kb
C Hit M Bx Bf Ba Ent Eval CacheX)as CacheY.
destruct(Y4P start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Yf6 h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaL in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yen y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh0 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(Yn _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaO _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgMR input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge Work
(YcK y en ws item kb bs pl rows n bo arr tx log builder msg fence first Frame CacheY)RM CodeCache Idx Order Kaddr Hi Fit Body)as CacheZ.
destruct(YfgZ input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys(Yn _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(Yfeh input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys(Yn _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:Ydy h ev ->YhB h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Yc9 dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(YrP start dx C Inside)as(amount&Arg&Small).
pose proof(YZu start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al)
(proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(YmL h y u5 ev rec(f_equal(@Yy _)Frame)Gy)as G5.
refine(YpN h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Yf6 h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(YcK z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QbVT.

Module QbVU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QbHP QbN6 QZ6 Qjg QZq Q8s Qo2 QbCr Qe2 QT Qng QbHW QbM QaU Qbq Qlc QQ QbP QeF Qab Qcg Qao QJ Qbw Qag Qbz QN QkE Qd8 Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Definition copy_span {F}(x:state 64 F)ev args:=
forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(Yaa(memory x)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(Yaa(memory x)ev 24)+w2n(Yaa(memory x)ev 32).

Lemma YgMT {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r ws item kb:
YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first ->panSem.code x=Yi ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\YbF z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yke _(YjP 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPV x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfPp x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(YeV x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first x z _ _ D B Low Cache).
- intros;rewrite G;reflexivity.
- rewrite G;reflexivity. }
split;[exact N|split;[exact(Yfh3 x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YRY x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma YgMU {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r ws item kb:
YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped x ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
Yad u ev ->copy_span u ev args) ->
evaluate(YzO,x)=(r,z) ->Yaf r ->
Ya3 z ev rec/\YbF z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache M B Buf Span Run Good.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\YbF u ws item kb bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y4z h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yen s t ev E Fp)(YfyS s t ws item kb bs pl rows n bo arr tx log builder msg fence first E D H G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yef Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcE copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YgMT u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o ws item kb K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(Yup copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkM _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Cache))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Cache))E Logic.I)as(I&_&K).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yef(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YO1 h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(Yfwz ws item kb bs pl rows n bo arr tx log builder msg fence first copy_pc y z ev rec 3 r CheckPC My Fr St R Lf K).
Qed.
End QbVU.

Module QbVV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qir QGb QZ6 Qjg Qrf QY QT Qah QU Qke QT7 QeZ Qan QaJ Qap Qaj Qn5 QgL QaU QqH QdH QdX QQ Qa8 QbP Qbm Qfv Qab Qai QaE Qcg QJ Qac Qag Qoy Qiu Qaa Q8O QN QGL QG Qat Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.



Theorem YgMV {F} root(start s t:state 64 F)op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first:
List.In op YAT ->reached root start YA s ->
eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
let C:=fun x:state 64 F=>YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first in
let Q:=fun x=>Ya3 x ev rec/\C x in
(forall h y r,reached root start(Yh(YtW op))h ->
Yl h=Yl s ->evaluate(Yh(YtW op),h)=(r,y) ->Yaf r ->Q y) ->
evaluate(YA,s)=(None,t) ->C t.
Proof.
intros Byte Site Fetch M Fr Lo Gap C Q Body Call.
pose proof(YiO root start s t _(proj1 M)Site Fetch Call)as At.
set(en:=Ya0 s(n2w op))in*.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }

assert(Post:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y Eq(St&K);split.
- exact(YhZ x y ev rec(f_equal(@Yy F)Eq)St).
- exact(YcK x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq K). }
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw root start en z op _ _ ret(YFI op Byte)(YFH op Byte)(proj1 M)Hop At Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exact(Post y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv root start en z op _ _ exn(YFI op Byte)(YFH op Byte)(proj1 M)Hop At Run)
as(h&y&Visit&Eq&Eval&Fin).
exact(Post y z Fin(Body h y _ Visit Eq Eval eq_refl)). }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w op)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Post z(set_locals(locals s)z)eq_refl(Transfer z _ Run Logic.I))).
- pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Post z entry eq_refl(Transfer z _ Run eq_refl))as((Ev&Cur&Empty&_) &Cache).
destruct(Ytt entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
refine(YcK u t ws item kb bs pl rows n bo arr tx log builder msg fence first End _).
refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first entry u _ _ D B _ Cache).
+intros key I;apply Keys;apply in_or_app;now left.
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
+intros q Bound;apply Words;lia.
Qed.

Theorem YgMW input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
(forall h,reached main sys body h ->Yl h=Yl s ->w2n target+20<=w2n bs \/(w2n Yz<=w2n target/\w2n target+20<=dimword 64) \/
forall en,reached body h(Yh guestFn_get_account)en ->Yd5 en bs tx target) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yaq=Some(ValWord(n2w 71)) ->
evaluate(YA,s)=(None,t) ->
YNU start(Yl s)bs pl rows n bo arr tx log builder msg fence first ->
YNU start(Yl t)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.

assert(K:FLOOKUP(globals s)Yee=Some(ValWord kb)).
{ pose proof(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (YA,s) (proj1 Ms)eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record&Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(YcK t(Yl t)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(YgMV main sys s t 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(YjU s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yil s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as(_&Lh).
pose proof(YcK(Yl s)h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
destruct(Yji s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
destruct(Yfx0 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb
D Sys Site U V Time Floor Order N Lim Ch Th(TK h Site Eq)Work
(conj Ch0(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh)))Run Good)as(Cy&Jy&_).
exact(conj(proj1(proj1(proj1 Jy)))Cy).
Qed.
End QbVV.

Module QbVW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg QjA QbVG QGb Qjg QbHQ Q1K Qar QY QU QbM QaU QQ QJ Qac QN Q1S QbVI QbVJ QbVM QbV2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem YgMX {F}(h t:state 64 F)q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ws item kb:
Yoh h ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped h ->Yad h ev ->Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->Yaf r ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Yoh t ws item kb bs pl rows n bo arr tx log builder msg fence first/\meter_cells h t ev \/
exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yoh u ws item kb bs pl rows n bo arr tx log builder msg fence first/\meter_cells h u ev/\
Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros C0 Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=>Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Yoh t ws item kb bs pl rows n bo arr tx log builder msg fence first/\meter_cells h t ev \/
exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yoh u ws item kb bs pl rows n bo arr tx log builder msg fence first/\meter_cells h u ev/\
Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\
evaluate(q,u)=(r,last) /\Yl t=Yl last).
change(Post t).
assert(Back:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Frame[(Fin&Saved&K)|(u&last&c&A&M&Buf&I&Saved&K&D&C&E&Eq)].
- left;split;[exact(Yf6 h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[exact(Yrd x y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Saved)|].
intros i Off;unfold Yj;rewrite(f_equal(@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj Saved(conj K(conj D(conj C(conj E(eq_trans Frame Eq)))))))))). }
assert(G0:meter_cells h h ev)by(intros i I;reflexivity).
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YgMA ws item kb bs pl rows n bo arr tx log builder msg fence first _ h h t h root stack ev rec tail l a b _ _ _ r C0 Ms S0 Bh Run Good)
as[(Done&Saved&K)|(u1&l1&v1&S1&M1&B1&C1&K1&Keep1&L1&R1&F1)];[left;exact(conj Done(conj Saved(YAK h h _ ev G0 K)))|].
apply(Back _ _ F1).
pose proof(YAK h h u1 ev G0 K1)as G1.
pose proof(Keep1 Buf0)as Buf1.
destruct(YgMD ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u1 l1 h root stack ev rec tail l a b _ _ _ _ r C1 Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&C2&K2&Keep2&A2&_&R2&F2).
apply(Back _ _ F2).
pose proof(YAK h u1 u2 ev G1 K2)as G2.
pose proof(Keep2 Buf1)as Buf2.
destruct(YgMA ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u2 l2 h root stack ev rec tail l a b _ _ _ r C2 Ms S2 B2 R2 Good)
as[(Done&Saved&K)|(u3&l3&v3&S3&M3&B3&C3&K3&Keep3&L3&R3&F3)];[left;exact(conj Done(conj Saved(YAK h u2 _ ev G2 K)))|].
apply(Back _ _ F3).
pose proof(YAK h u2 u3 ev G2 K3)as G3.
pose proof(Keep3 Buf2)as Buf3.
destruct(YgMA ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u3 l3 h root stack ev rec tail l a b _ _ _ r C3 Ms S3 B3 R3 Good)
as[(Done&Saved&K)|(u4&l4&v4&S4&M4&B4&C4&K4&Keep4&L4&R4&F4)];[left;exact(conj Done(conj Saved(YAK h u3 _ ev G3 K)))|].
apply(Back _ _ F4).
pose proof(YAK h u3 u4 ev G3 K4)as G4.
pose proof(Keep4 Buf3)as Buf4.
destruct(YgMA ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u4 l4 h root stack ev rec tail l a b _ _ _ r C4 Ms S4 B4 R4 Good)
as[(Done&Saved&K)|(u5&l5&v5&S5&M5&B5&C5&K5&Keep5&L5&R5&F5)];[left;exact(conj Done(conj Saved(YAK h u4 _ ev G4 K)))|].
apply(Back _ _ F5).
pose proof(YAK h u4 u5 ev G4 K5)as G5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YgMC ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u5 l5 h root stack ev rec tail l a b _ _(strlit "sat_word")_ _ r Ar6 C5 Ms S5 B5 R5 Good)
as[(Done&Saved&K)|(u6&l6&v6&S6&M6&B6&C6&K6&Keep6&L6&R6&F6)];[left;exact(conj Done(conj Saved(YAK h u5 _ ev G5 K)))|].
apply(Back _ _ F6).
pose proof(YAK h u5 u6 ev G5 K6)as G6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YgMC ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u6 l6 h root stack ev rec tail l a b _ _(strlit "words_of")_ _ r Ar7 C6 Ms S6 B6 R6 Good)
as[(Done&Saved&K)|(u7&l7&v7&S7&M7&B7&C7&K7&Keep7&L7&R7&F7)];[left;exact(conj Done(conj Saved(YAK h u6 _ ev G6 K)))|].
apply(Back _ _ F7).
pose proof(YAK h u6 u7 ev G6 K7)as G7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YgMC ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u7 l7 h root stack ev rec tail l a b _ _(strlit "extend_memory_cost1")_ _ r Ar8 C7 Ms S7 B7 R7 Good)
as[(Done&Saved&K)|(u8&l8&v8&S8&M8&B8&C8&K8&Keep8&L8&R8&F8)];[left;exact(conj Done(conj Saved(YAK h u7 _ ev G7 K)))|].
apply(Back _ _ F8).
pose proof(YAK h u7 u8 ev G7 K8)as G8.
pose proof(Keep8 Buf7)as Buf8.
destruct(YgMB ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u8 l8 h root stack ev rec tail l a b _ _ _ _ r C8 Ms S8 B8 R8 Good)
as[(Done&Saved&K)|(u9&l9&v9&S9&M9&B9&C9&K9&Keep9&L9&R9&F9)];[left;exact(conj Done(conj Saved(YAK h u8 _ ev G8 K)))|].
apply(Back _ _ F9).
pose proof(YAK h u8 u9 ev G8 K9)as G9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YgMC ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u9 l9 h root stack ev rec tail l a b _ _(strlit "add_sat")_ _ r Ar10 C9 Ms S9 B9 R9 Good)
as[(Done&Saved&K)|(u10&l10&v10&S10&M10&B10&C10&K10&Keep10&L10&R10&F10)];[left;exact(conj Done(conj Saved(YAK h u9 _ ev G9 K)))|].
apply(Back _ _ F10).
pose proof(YAK h u9 u10 ev G9 K10)as G10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact C10|];split;[exact G10|]]]]].
split.
- unfold Ya in*.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End QbVW.

Module QbVX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QbHP QbVH QbVP QGb QZ6 Qjg QZq Qxf QMa QbHK Qpm Qar Qe2 QY QU Qau Qff QcH QbM Qaj Qn5 QaU Qbq QqH QdX QQ QbT QbP QeF Qab Qai QJ Qac Qag Qbo Qaa QN QG Qav Q1S QbVI QbVJ QbVM QbV2 QbVW.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem YgMY input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yoh h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Yoh t ws item kb bs pl rows n bo arr tx log builder msg fence first/\(Ydy h ev ->YhB h t ev rec) \/
YzL(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Yoh u ws item kb bs pl rows n bo arr tx log builder msg fence first/\(Ydy h ev ->YhB h u ev rec) /\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Cache Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:Ydy h ev ->YhB h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(YgMX h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb Cache Ms Buf Bh Run0 Good)
as[(Done&Saved&K)|(u3&l3&c&S3&M3&Buf3&B3&Cache3&K3&A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact Saved|intro Al;exact(YpN h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
assert(G3:Ydy h ev ->YhB h u3 ev rec)
by(intro Al;exact(YpN h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yef(effect_function YtO 2)Ye8=true)by(vm_compute;reflexivity).
assert(Ch:Yef(effect_function YcH 2)Ye8=true/\
keeps_local(strlit "addr")Ye8=true/\keeps_local(strlit "acc")Ye8=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(Yrd l3 t ws item kb bs pl rows n bo arr tx log builder msg fence first F3(YgM6 ws item kb bs pl rows n bo arr tx log builder msg fence first Ye8 u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Cache3)). }
intro Al;apply(YmL h l3 t ev rec(f_equal(@Yy _)F3)).
exact(YF7 h u3 l3 ev rec(G3 Al)(YC9 Ye8 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Yf6 h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YO1 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye8 2 _ Cc M3 B3 E Lf). }
pose proof(YgM6 ws item kb bs pl rows n bo arr tx log builder msg fence first Ye8 u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Cache3)as Cache4.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first Ye8 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfh0 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGw u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgMG u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")ws item kb
M4(conj N(conj I4(conj LF4(proj2 IS4))))Cache4 A4 C4 E5)as Cache5.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ysl Ye8 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Yc1 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGw,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Cache5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(YpN h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YF7 h u3 u4 ev rec(G3 Al)(YC9 Ye8 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End QbVX.

Module QbVY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA Qir QZ6 Qjg Qah Qh2 QbM Qx6 QQ QbP Qi7 QJ QN QdB QG Qav Qae Q1S QbVI QbVJ QbVM QbV2 QbVW QbVX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import Qw3 Qar Qas.
Section Data.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma YgMZ(s t:state 64 F):
(forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->C s ->C t.
Proof.
intros Keys Ws D B Keep(P&Cache);split.
- apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache P).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yz)with scratchStart in Max;lia.
- exact(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first s t Keys Ws D B Keep Cache).
Qed.
End Data.

Lemma YgMa {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ws item kb:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "extend_memory")args Yc9 ls rt ->
evaluate(Yc9,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yoh t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(YgMZ ws item kb bs pl rows n bo arr tx log builder msg fence first x t K _ Dom Be _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yc9,u) (proj1 M)eq_refl _ _ Body).
- intros addr Bound;apply Low;change(w2n Yz)with scratchStart;lia.
Qed.
End QbVY.

Module QbVZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QbVQ QbVR QbVS QGb Qjg QZq QbHV QbSD QbHO Qxf QMa Qar QT QU Qnk Qh2 Qan Qff QZ QbM Qaj Qx6 QaU QQ Qa8 QbP Qab Qai QJ QaV Qcd Qac Qag Qbo Qaa QN QbGO QG Qd8 Qam Qav Qae Q1S QbVI QbVJ QbVM QbV2 QbVW QbVX QbVY.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem YgMb input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->Yoh h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Yoh t ws item kb bs pl rows n bo arr tx log builder msg fence first/\(Ydy h ev ->YhB h t ev rec) \/
YzL fb h ev(strlit "warm_after_charge") /\YzL fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h YzO u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Yoh u ws item kb bs pl rows n bo arr tx log builder msg fence first/\(Ydy h ev ->YhB h u ev rec) /\
evaluate(YzO,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Work Cache Run Good Low.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgMY input ctxt s0 k YxD h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Root Buf Bh U P Cache Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&CacheX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold YxD in S,Rx.
destruct(YkM _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y87 x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBx x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc1 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgMa start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ws item kb
C Hit M Bx Bf Ba Ent Eval CacheX)as CacheY.
destruct(Y4P start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Yf6 h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaL in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yen y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh0 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(Yn _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaO _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgML input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge Work
(Yrd y en ws item kb bs pl rows n bo arr tx log builder msg fence first Frame CacheY)RM CodeCache Idx Order Kaddr Hi Fit Body)as CacheZ.
destruct(YfgZ input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys(Yn _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(Yfeh input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys(Yn _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:Ydy h ev ->YhB h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Yc9 dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(YrP start dx C Inside)as(amount&Arg&Small).
pose proof(YZu start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al)
(proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(YmL h y u5 ev rec(f_equal(@Yy _)Frame)Gy)as G5.
refine(YpN h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Yf6 h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(Yrd z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QbVZ.

Module QbVa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QbHP QbN6 QZ6 Qjg QZq Q8s Qo2 QbCr Qe2 QT Qng QbHW QbM QaU Qbq Qlc QQ QbP QeF Qab Qcg Qao QJ Qbw Qag Qbz QN QkE Qd8 Qam Q1S QbVI QbVJ QbVM QbV2 QbVW QbVX QbVY QbVZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Definition copy_span {F}(x:state 64 F)ev args:=
forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(Yaa(memory x)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(Yaa(memory x)ev 24)+w2n(Yaa(memory x)ev 32).

Lemma YgMc {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r ws item kb:
Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first ->panSem.code x=Yi ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\Yoh z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yke _(YjP 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPV x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfPp x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(YeV x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
refine(YgMZ ws item kb bs pl rows n bo arr tx log builder msg fence first x z _ _ D B Low Cache).
- intros;rewrite G;reflexivity.
- rewrite G;reflexivity. }
split;[exact N|split;[exact(Yfh3 x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YRY x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma YgMd {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r ws item kb:
Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped x ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
Yad u ev ->copy_span u ev args) ->
evaluate(YzO,x)=(r,z) ->Yaf r ->
Ya3 z ev rec/\Yoh z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache M B Buf Span Run Good.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\Yoh u ws item kb bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y4z h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yen s t ev E Fp)(YgM3 s t ws item kb bs pl rows n bo arr tx log builder msg fence first E D H G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yef Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcE copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YgMc u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o ws item kb K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(Yup copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkM _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Cache))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Cache))E Logic.I)as(I&_&K).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yef(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YO1 h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(YgM6 ws item kb bs pl rows n bo arr tx log builder msg fence first copy_pc y z ev rec 3 r CheckPC My Fr St R Lf K).
Qed.
End QbVa.

Module QbVb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjA QbVT QbVU QGb QbVV Qjg QbSI QbSJ Q8s Qrf QT Qah Qke QT7 Qan QaJ QaF QbM Qaj Qn5 QaU QqH QdH QdX QQ Qa8 QbP Qbm Qfv Qab Qai Qcg Qao QJ QaV Qcd Qac Qag Qaa Q8O QN QG Qd8.
Import Q1S QbVI QbVJ QbVM QbV2 QbVW QbVX QbVY QbVZ QbVa.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Theorem YgMe input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
Yd8 h ->Yad h ev ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Ya9 start ws ->Yoh h ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yaf r ->
Ya3 y ev rec/\Yoh y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Work Cache Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgMb input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Sys Site Time Order Bh Live Floor U V Work Cache Run Good Ty)
as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y6N h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl
(Y8g h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgMd u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r ws item kb Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YhZ last y ev rec(f_equal(@Yy _)Frame)St)(Yrd last y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cl)).
Qed.

Theorem YgMf input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
Yd8 s ->Yad s ev ->
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yaq=Some(ValWord(n2w 60)) ->
evaluate(YA,s)=(None,t) ->
Ya9 start ws ->Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yoh t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Work Input.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
refine(YgLg main sys s t 60 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
ltac:(cbn;auto 8)At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(YjU s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yil s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(Yrd s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yji s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yen s h ev(f_equal(@Yy _)Eq)Buf)as Bh.
assert(Rh:Yd8 h).
{ intros child A;change(Yyf(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YF(Yl s)child);rewrite<-Eq;exact A. }
exact(YgMe input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Work Ch0 Run Good).
Qed.
End QbVb.

Module QbVc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QbHP QZq QbHQ Qxf QMa QOu QDI QbVD QbHK Qpm Qar Qe2 QY QU Qau QrP Qff QcH QbM Qaj Qn5 QaC QaU Qbq QqH QdX QQ QbT QbP QeF Qab Qai QJ Qac Qag Qbo Qaa QN QG Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem YgMg input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\(Ydy h ev ->YhB h t ev rec) \/
YzL(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\(Ydy h ev ->YhB h u ev rec) /\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Before After Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:Ydy h ev ->YhB h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(Yfgd h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact(YyO h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H Rows)|intro Al;exact(YpN h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(YyO h u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H3 Rows)as Rows3.
assert(G3:Ydy h ev ->YhB h u3 ev rec)
by(intro Al;exact(YpN h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yef(effect_function YtO 2)Ye8=true)by(vm_compute;reflexivity).
assert(Ch:Yef(effect_function YcH 2)Ye8=true/\
keeps_local(strlit "addr")Ye8=true/\keeps_local(strlit "acc")Ye8=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(YcN l3 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F3(Yfg9 Ye8 u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3)). }
intro Al;apply(YmL h l3 t ev rec(f_equal(@Yy _)F3)).
exact(YF7 h u3 l3 ev rec(G3 Al)(YC9 Ye8 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Yf6 h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YO1 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye8 2 _ Cc M3 B3 E Lf). }
pose proof(Yfg9 Ye8 u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first Ye8 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfh0 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGw u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgLv u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")floor kbuf address lo items
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ysl Ye8 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Yc1 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGw,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(YpN h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YF7 h u3 u4 ev rec(G3 Al)(YC9 Ye8 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End QbVc.

Module QbVd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QDI Qah Qh2 QM7 QrP QbM Qx6 QaC QQ QbP Qi7 QJ Qb4z QN QdB QG Qad Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Example expand_counter_frame:List.Forall YdGy rollback_counter_keys.
Proof. repeat(apply Forall_cons;[unfold YdGy;split;vm_compute;reflexivity|]);constructor. Qed.

Lemma YgMh {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv floor kbuf address lo items:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "extend_memory")args Yc9 ls rt ->
evaluate(Yc9,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Before After Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yww x t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Rows _ _ Before After).
- constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros addr End;apply Low;exact(N.le_trans _ _ _ End Max).
- intros key I;destruct(proj1(Forall_forall _ _)expand_counter_frame key I)as(Closed&Ok).
exact(Yap key YdGs Closed(Yc9,u) (proj1 M)Ok _ t Body).
Qed.
End QbVd.

Module QbVe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QZq QbVc QbHV QbVd QbSD QbVB QbHO Qxf QMa QDI Qar QT QU Qnk Qh2 Qan QrP Qff QZ QbM Qaj Qx6 QaC QaU QQ Qa8 QbP Qab Qai QJ QaV Qac Qag Qbo Qaa QN QbGO QG Qd8 Qaz Qam Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem YgMi input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\(Ydy h ev ->YhB h t ev rec) \/
YzL fb h ev(strlit "warm_after_charge") /\YzL fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h YzO u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\(Ydy h ev ->YhB h u ev rec) /\
evaluate(YzO,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Rows Run Good Low.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgMg input ctxt s0 k YxD h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D Root Buf Bh U P Before After Rows Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&RowsX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold YxD in S,Rx.
destruct(YkM _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y87 x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBx x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc1 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgMh start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv floor kbuf address lo items
C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
destruct(Y4P start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Yf6 h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaL in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yen y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh0 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(Yn _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaO _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgLs input ctxt s0 k sys en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After
(YcN y en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(YfgZ input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys(Yn _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(Yfeh input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys(Yn _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:Ydy h ev ->YhB h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Yc9 dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(YrP start dx C Inside)as(amount&Arg&Small).
pose proof(YZu start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al)
(proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(YmL h y u5 ev rec(f_equal(@Yy _)Frame)Gy)as G5.
refine(YpN h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Yf6 h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(YcN z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QbVe.
