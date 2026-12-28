From Candidate Require Import ProofBatch0054 ProofBatch0084 ProofBatch0005 ProofBatch0056 ProofBatch0067 ProofBatch0057 ProofBatch0086 ProofBatch0094 ProofBatch0055 ProofBatch0000 ProofBatch0035 ProofBatch0004 ProofBatch0009 ProofBatch0045 ProofBatch0001 ProofBatch0063 ProofBatch0062 ProofBatch0036 ProofBatch0066 ProofBatch0023 ProofBatch0042 ProofBatch0014 ProofBatch0131 ProofBatch0015 ProofBatch0120 ProofBatch0129 ProofBatch0132 ProofBatch0076 ProofBatch0043 ProofBatch0013 ProofBatch0134 ProofBatch0133 ProofBatch0065 ProofBatch0018 ProofBatch0080 ProofBatch0078 ProofBatch0118 ProofBatch0053 ProofBatch0127 ProofBatch0077 ProofBatch0024 ProofBatch0075 ProofBatch0083 ProofBatch0130 ProofBatch0047 ProofBatch0099 ProofBatch0103 ProofBatch0073 ProofBatch0074 ProofBatch0070 ProofBatch0022 ProofBatch0068 ProofBatch0046 ProofBatch0006 ProofBatch0044 ProofBatch0051 ProofBatch0030 ProofBatch0079 ProofBatch0069 ProofBatch0095 ProofBatch0110 ProofBatch0061 ProofBatch0124 ProofBatch0096 ProofBatch0058 ProofBatch0082 ProofBatch0089 ProofBatch0059 ProofBatch0091 ProofBatch0092 ProofBatch0121 ProofBatch0037 ProofBatch0027 ProofBatch0016 ProofBatch0007 ProofBatch0085 ProofBatch0003 ProofBatch0081 ProofBatch0020 ProofBatch0100 ProofBatch0122 ProofBatch0090 ProofBatch0123 ProofBatch0126 ProofBatch0125 ProofBatch0128 ProofBatch0114 ProofBatch0026 ProofBatch0088 ProofBatch0087 ProofBatch0093 ProofBatch0064 ProofBatch0019 ProofBatch0098 ProofBatch0072 ProofBatch0071 ProofBatch0052 ProofBatch0116 ProofBatch0104 ProofBatch0107 ProofBatch0097 ProofBatch0012 ProofBatch0106 ProofBatch0109 ProofBatch0038 ProofBatch0028 ProofBatch0029 ProofBatch0034 ProofBatch0060 ProofBatch0039 ProofBatch0041 ProofBatch0033 ProofBatch0008 ProofBatch0105 ProofBatch0101 ProofBatch0117 ProofBatch0011.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list extra.
From Galette.HOL.src.coretypes Require option.
From InitE Require Parameters.

Module QcfV.
Import QaH Qik.
Import Qag QeH Qby.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QdZ Qpu QlA QanF Q0k QaAK QVW QaA6 Qas Qel QU Qm6 Qpy Qav Qap QZ Qaq Qcj Qak Qmg Qi5 Qa4 QbC QqL QgM QQ QcP QcQ Qea Qab Qai Qct QJ QhL Qac QaHy Qa6a Qaa QaQ QN QpO QG Qxl QsN Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import QtJ Qr1 Qa8E Qdw Qdp Qlp Qam Qad.
Import QbJG QaWS QbBo Q38 QnX QblU Qc9 Qah Qc1 Qqk.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma cache_frame s t:state_frame t=state_frame s ->Ready s ->Ready t.
Proof.
intros Same (A & C);split.
- exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same A).
- exact(live_child_frame initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t Same C).
Qed.

Lemma cache_stack stmt s t fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow (Init & C);split.
- exact(account_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room stmt s t fuel r Static M Fr Run Flow Init).
- destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr (proj2 Init) Run Flow)as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B
(stack_phrase_ws stmt s t fuel r Static M Run Flow) _ C).
split;[intros i I;apply Keys;apply in_or_app;now right|exact W].
Qed.

Lemma cache_operand s t:mapped s ->operand_heap s t ->startup_stack t ev rec ->Ready s ->Ready t.
Proof.
intros M Op St (R & C);split.
- exact(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t M Op St R).
- destruct Op as(K & D & B & W).
pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B _ _ C).
+ now rewrite K.
+ split;[intros;now rewrite K|exact W].
Qed.

Theorem cache_account_tail input ctxt s0 k fb T chg (ext:bool) h t r lower root stack tail l (builder:Qas.builder_region) a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->

(forall en z v aa ak,
reached fb h (account_lookup_body ext) en ->reached QG.entry_call start (account_lookup_body ext) en ->lower<=clock z ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z) ->
Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Final & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(cache_operand h t Ms Done (proj1(proj1(proj2(proj2 Final)))) Init)|apply(cache_frame l1 t F1)].
pose proof(cache_operand h u1 Ms Keep1 (proj1(proj1(proj2(proj2 B1)))) Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(cache_frame l2 l1 F2).
pose proof(cache_operand u1 u2 M1 Keep2 (proj1(proj1(proj2(proj2 B2)))) Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Final & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(cache_operand u2 l2 M2 Done (proj1(proj1(proj2(proj2 Final)))) Rows2)|apply(cache_frame l3 l2 F3)].
pose proof(cache_operand u2 u3 M2 Keep3 (proj1(proj1(proj2(proj2 B3)))) Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(cache_stack chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(cache_stack chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
assert(Rows5:Ready u5).
{ pose proof(registered_warm_local bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR (proj1(proj1 Rows4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(history_warm_keeps u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 Rows4)as(Reg & Cold & Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(bal_warm,u4)(proj1 M4)eq_refl _ _ E5)
(fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O) _ Cold Cache).
intros world _ (Front & _) addr Lo Hi.
assert(Base:runtime_message_tables u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88) addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(account_lookup_name ext)=Some([(strlit "addr",One)],(account_lookup_body ext,account_lookup_shape ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(account_lookup_name ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(account_lookup_name ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cache_frame last l3 Ft).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia) Ben Kaddr Body (cache_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(cache_stack T u6 last 3 r Ct (path_mapped _ _ _ _ Ms Next) Fr Tail Lf
(cache_frame z u6 eq_refl HZ)).
Qed.
End Account.
End QcfV.

Module QcfW.
Import Qaf.
Import Qam QadI Qe4 Qfk Qad.
Import HostMemory.
Import Qa2X QZ QY.
Import Qae Qb6K QbTv.
Import QrJ.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qacz Qaw Qas QT QU Q8n Qbn Qap Qak Qa4 QQ Q2q Qab Qai QcT Qan QJ Qq7 Qbhl QRM Qdw QgP Qaa QaQ QN QG Qbk QdJ Qdp.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Q1n Qapn.
Section ReadLinks.
Variable deploy:prog 64.

Theorem ordinary_linked_read (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->
(forall (call:state 64 HostMemory.HostMemory) dst,runtime_tables_owning call bs tx msg fence first owns ->caller_table_links call ->
(gas_cell call tx 8=Word dst \/gas_cell call bs 72=Word dst) ->query_tx_key call dst key) ->
(forall a,watch a ->w2n sponge_frontier<=w2n a /\input_nibble_order start a) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid /\
(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Bounds Cover Before Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(conj(proj1 result)(proj2(proj2 result))))(read_joint_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Included _ _ (or_intror(conj eq_refl eq_refl))) Before
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.Qapn.pre_getter_checked]) caller_table_links mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(payment_links_packet s t bs tx msg fence first h top owns h 0 (proj1 Reg) H T
(proj1 S) ltac:(lia) (or_intror eq_refl) B G Dom Byte (fun a Bound _=>Keep a Bound) Q).
- intros site f args x body ls rt r z -> Site Args Enter call Body Flow Cut Reg Q.
destruct(linked_getter_setters deploy Choice en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve
site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L & R & Kept).
split;[exact L|split;[exact R|]].
intros a A;destruct(Cover a A)as(b & len & O & Fit);exact(Kept b len a O Fit).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
exact(payment_witness_links child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) U P (proj1 Reg) Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Align & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Bounds a W)as(L & Order).
destruct(under_output_nibble input ctxt s0 k _ en child x a D Origin At Order)as(nib2 & Key2 & Gap2).
rewrite Bound in Key2;injection Key2 as <-.
destruct(Cover a W)as(b & size & O & (Lo & Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet (w2n stop-w2n packet) ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End ReadLinks.
End QcfW.

Module QcqI.
Import QbJE QbJF Qazm Qik.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QQQ Qd5 Qav Qbn Qap Qak QQ Qai QcT QJ QHy Qa7m Qa0Y QrJ QN QG Qaz QdJ.
Import QRP QabQ Q35 QaHd QaLF Qdw QaQ Qam QU Qc1 Qhq.
Import QT Qdp.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import QbBo Qa2g QnX Qaam Qik Qc9 Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import QcfW Qb61 QT5 Qbfw QiY Qim Qi5 QaHy Qads.
Theorem ordinary_getter_words input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start (function_body guestFn_get_account) en ->reached QG.entry_call start (function_body guestFn_get_account) en ->
evaluate((function_body guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

has_word en(strlit "addr")key ->w2n(block_key_address bs)+59<=w2n tx ->readable_key bs tx msg fence first en key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid /\
(forall world,witness_cache_after_workspaces start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links.
set(watch:=fun a:word 64=>exists world,witness_cache_after_workspaces start world /\w2n world<=w2n a /\w2n a+8<=w2n bs).
assert(Bounds:forall a,watch a ->w2n sponge_frontier<=w2n a /\input_nibble_order start a).
{ intros a (world & (Front & _ & _ & nib & K & Bound) & Lo & Hi).
split;[lia|intros q Q;rewrite K in Q;injection Q as <-;lia]. }
assert(Cover:forall a,watch a ->exists b len,owns b len /\contained_word b len a).
{ intros a (world & (Front & _) & Lo & Hi).
exists(n2w 88),(w2n bs+80-88);split;[apply Included;left;left;left;right;right;right;right;right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
assert(Before:forall a,watch a ->w2n a+8<=w2n packet).
{ intros a (world & _ & _ & Hi).
destruct(proj1 Reg)as(h & o & f & w & _ & _ & _ & B & T & F & _);lia. }
destruct Query as[Sep|Created].
- destruct(ordinary_linked_read _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key watch
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg
(fun call dst R L Slot=>separated_account_query call bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first dst key
(runtime_subset call bs tx msg fence first _ owns R (fun p len H=>Included p len(or_introl H))) L Gap Slot Sep)
Bounds Cover Before Reg Links)as(R & L & Keep).
split;[exact R|split;[exact L|intros world W a Lo Hi;apply Keep;exists world;auto]].
- destruct(created_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Created Reg Links)as(R & L).
split;[exact R|split;[exact L|]].
destruct Created as(Al & _ & X & RX & Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X (proj1 Reg) RX)as Both.
pose proof(created_address_owned en bs tx msg fence first key wide Both (or_intror Address) Al)as Held.
assert(C:forall a,watch a ->exists b len,wide b len /\contained_word b len a).
{ intros a W;destruct(Cover a W)as(b & l & O & Fit);exists b,l;exact(conj(or_introl O)Fit). }
intros world W a Lo Hi.
refine(proj2(ordinary_read_low _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val watch
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room (fun p l Q=>or_introl(Included p l Q))
(ex_intro _ key(conj Arg Held)) Bounds C (conj Both(proj2 Reg)))a _).
exists world;auto.
Qed.
End QcqI.

Module Qb62.
Import Qaf.
Import QcqI.
Import QbJE QbJF Qazm Qik.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QQQ Qd5 Qav Qbn Qap Qak QQ Qai QcT QJ QHy Qa7m Qa0Y QrJ QN QG Qaz QdJ.
Import QRP QabQ Q35 QaHd QaLF Qdw QaQ Qam QU Qc1 Qhq.
Import QT Qdp.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import QbBo Qa2g QnX Qaam Qik Qc9 Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import QcfW Qb61 QT5 Qbfw QiY Qim Qi5 QaHy Qads.
Theorem ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start (function_body guestFn_get_account) en ->reached QG.entry_call start (function_body guestFn_get_account) en ->
evaluate((function_body guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

has_word en(strlit "addr")key ->w2n(block_key_address bs)+59<=w2n tx ->w2n bs<=w2n arr+128 ->readable_key bs tx msg fence first en key ->
lookup_indexes en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
caller_table_links en ->G en ->caller_table_links mid /\G mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Base Query Ix G Links (Reg & Cold & Cache).
destruct(ordinary_getter_words input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links)as(R & L & Low).
split;[exact L|split;[exact R|]].
assert(Frame:preserves_reservations en mid bs tx msg fence first).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(join_reservations en bs tx msg fence first owns more (proj1 Reg) T)as Both.
destruct(ordinary_getter_words input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room (fun p l Q=>or_introl(Included p l Q)) Arg Gap Query
(conj Both(proj2 Reg)) Links)as(Rw & _).
exact(runtime_subset mid bs tx msg fence first more wide (proj1 Rw)(fun p l H=>or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Root)as M.
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_get_account,en) M eq_refl _ _ Run)
Frame _ (fun world _=>Low world) Cold Cache).
intros more T b len a O H (Lo & Hi).
pose proof(readable_key_reads bs tx msg fence first en key Query (proj2(proj2 Ix)))as Read.
refine(history_getter_tracked input ctxt s0 k en mid val lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Root U P Run Time ltac:(lia) key Read Arg Ix more T a _).
split;[lia|exists b,len;exact(conj O(conj Lo Hi))].
Qed.
End Qb62.

Module Qc1q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q12 Qas Qaw QaH Qbh Qaks Qcs Qfd Qarg QkB Qam Qar QaS Qa2 Qbj QbL Qad QY QaX QZ QaJ QU Qbn Qi4 Qbe Qbw QaG.
Import lemmas.
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.

Import Qbho QcFK Qawo Qd5 Qdw Qdp.
Import Qh4.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.

Theorem ordinary_get_code_words (s t:state 64 F)rv:
let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+64<=w2n arr+128 ->G s ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->G t /\
forall p len a,owns p len ->contained_word p len a ->
(w2n a+8<=w2n bs \/w2n arr+128<=w2n a) ->memory t a=memory s a.
Proof.
intros key M Sk Early Inv Run.
assert(Sub:forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros;apply Cover;now left).
assert(Frame:forall u v:state 64 F,mapped u ->G u ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->G v).
{ intros u v Mu T Mem Gl D B;refine(registered_key_area u v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
Mu Gl D B _ Sub Early Bounds T);intros;now rewrite Mem. }
assert(Fit:w2n key+52<=dimword 64)by(destruct Bounds as(_ & _ & _ & E & _);pose proof(w2n_lt tx);lia).
destruct(get_code_storage_key_transition s t key rv M Sk Fit Run)
as[(Same & Dom & Byte)|(u & mid & At & K & Gl & D & B & Write & Mark & Final & Dom & Byte)].
- split;[exact(Frame s t M Inv (f_equal fst Same)(f_equal snd Same) Dom Byte)|].
intros;now rewrite(f_equal fst Same:memory t=memory s).
- pose proof(registered_key_area s u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M Gl D B Write Sub Early Bounds Inv)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(returning_mark_read u mid 40 "k" tx (table_address q) key (proj1 Mu) Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(Bound:gas_cell en tx(record_offset spec)=Word(table_address q)).
{ change(gas_cell(state_frame en)tx 40=Word(table_address q));rewrite Entry;exact(proj2 Slot). }

pose proof(transient_query bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(owned_transaction_mark en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (table_address q) key (n2w 1) r owns spec
Cover Me (proj1 Ie)(proj2 Ie) Member ltac:(cbn;tauto) Bound Query Tab Key Val Ev)as(Done & Keep).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End (f_equal fst Final)(f_equal snd Final) Dom Byte)|].
intros p len a O Cell Outside.
rewrite(f_equal fst Final:memory t=memory mid),(f_equal memory Exit:memory mid=memory fin),
(Keep p len a O Cell),(f_equal memory Entry:memory en=memory u).
pose proof(proj1(proj1 Inv))as(hp & os0 & fs0 & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
pose proof(block_key_above_record bs ltac:(lia))as Above.
apply Write;unfold key in *;lia.
Qed.
End Lookup.
End Qc1q.

Module QdAZ.
Import Qaf.
Import QcqI.
Import QbJE QbJF Qazm Qik.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QQQ Qd5 Qav Qbn Qap Qak QQ Qai QcT QJ QHy Qa7m Qa0Y QrJ QN QG Qaz QdJ.
Import QRP QabQ Q35 QaHd QaLF Qdw QaQ Qam QU Qc1 Qhq.
Import QT Qdp.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import QbBo Qa2g QnX Qaam Qik Qc9 Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import QcfW Qb61 QT5 Qbfw QiY Qim Qi5 QaHy Qads.

Import Qc1q.

Theorem ordinary_get_code_cache (start en mid:state 64 HostMemory.HostMemory) val bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
evaluate(function_body guestFn_get_code,en)=(Some(panSem.Return val),mid) ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
caller_table_links en ->G en ->caller_table_links mid /\G mid.
Proof.
intros M Sk Early Bounds Room Included Run G Links (Reg & Cold & Cache).
destruct(ordinary_get_code_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Included Room Bounds en mid val M Sk Early (conj Reg Links) Run)as((R & L) & Low).
split;[exact L|split;[exact R|]].
assert(Both:forall more,runtime_tables_owning en bs tx msg fence first more ->
runtime_tables_owning mid bs tx msg fence first more /\
forall b len a,more b len ->contained_word b len a ->w2n arr+128<=w2n a ->memory mid a=memory en a).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(join_reservations en bs tx msg fence first owns more (proj1 Reg) T)as All.
destruct(ordinary_get_code_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p l Q=>or_introl(Included p l Q)) Room Bounds en mid val M Sk Early (conj(conj All(proj2 Reg)) Links) Run)
as((Rw & _) & Keep).
split;[exact(runtime_subset mid bs tx msg fence first more wide (proj1 Rw)(fun p l H=>or_intror H))|].
intros b len a O C H;exact(Keep b len a (or_intror O) C (or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_get_code,en) (proj1 M) eq_refl _ _ Run)
(fun more T=>proj1(Both more T)) _ _ Cold Cache).
- intros more T b len a O Hi C;exact(proj2(Both more T)b len a O C (N.le_trans _ _ _ Hi(proj1 C))).
- intros world _ (Front & _) a Lo Hi.
refine(Low (n2w 88)(w2n bs+80-88)a _ _ (or_introl Hi)).
+ apply Included;left;left;left;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia.
Qed.
End QdAZ.

Module Qc1r.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH Qy0 Qpu Qa27 Qa8s Qc1 Qas QT QU QaEo Qap Qak QL8 QL7 Qi5 Qsl QQ QcP Qa6 Qab Qai QJ QhL Qg2 Qac Qamz QbJw QaHy Qaa QaH QN QG Qaz Qao Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import QaZy QbN2 Qbho Qawo Qd5 Qdw Qdp QrJ Qbn Qaw QdJ.
Import Qb62 QdAZ QnX Q38 Qit QLx Qim.
Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.

Theorem ordinary_external_cache input ctxt s0 k ex ef v lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
let Live:=fun x=>caller_table_links x /\QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start x in
Live ex ->Live ef.
Proof.
intros D start (out & Init & Path) U P Time Nib Sp Pl Early Addr Hi Fit Run Live Gex.
assert(Move:forall s t,state_frame t=state_frame s ->Live s ->Live t).
{ intros s t E (L & C);exact(conj(caller_table_links_frame s t E L)
(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t E C)). }
pose proof(Qaa.reached_trans _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Move ex en eq_refl Gex)as Gen.
pose proof(receipt_lookup_indexes en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(runtime_subset en bs tx msg fence first _ owns (proj1(proj1(proj2 Gen))) (fun p l Q=>Cover p l(or_introl Q))) (proj1 Gen) ltac:(lia))as Ix.
pose proof(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target
D U P Nib Sp Pl ltac:(lia) ltac:(lia)
(ex_intro _ out(conj Init(Qaa.reached_trans _ _ _ _ _ _ Path In)))
(Qaa.reached_trans _ _ _ _ _ _ At In) Body ltac:(lia) Room Cover eq_refl ltac:(lia) ltac:(lia) (or_introl(or_intror(conj Hi Fit))) Ix (proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(exists [(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.

pose proof(Move z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof(proj1(proj1(proj2 Ge2))) as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(ordinary_get_code_cache start en2 z2 v2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Me2 Sk Early Bounds Room Cover Body2 (proj1 Ge2) (proj2 Ge2))as G2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }

apply(Move u2 last2 Final).
exact(Move z2 u2 eq_refl G2).
Qed.
End Lookup.
End Qc1r.

Module QdA0.
Import Qct.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu QaAK QZ7 QbXC QaA6 Qnc Qas Qel QY QU Qav Qcj Qcq Qak Qmg Qa4 QbC QqL QgM QQ QcP QcQ Qea Qab Qai QJ Qac Qamz Qa6a Qbx Qaa QN QG Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import QblU.
Import QtJ Qr1 Qa8E Qdw Qdp Qlp Qam Qad.
Import QcfV QaWS QbBo QnX Qc9 Qah Qc1 Qqk QaH Qik Qa6a.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Theorem ordinary_copy_charge input ctxt s0 k q h t r lower root stack tail l (builder:builder_region) a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\Ready t \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\Ready u /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(copy_binding_cells h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;exact(conj Done(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h t Ms H (proj1(proj1(proj2(proj2 Done)))) Init)). }
pose proof(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h u3 Ms H3 (proj1(proj1(proj2(proj2 B3)))) Init)as W3.
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec l3 t F3
(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_charge u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_charge u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
pose proof(proj2(buffered_phrase copy_charge u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
{ pose proof(registered_warm_local bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c (strlit "acc") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR (proj1(proj1 W4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(history_warm_keeps u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 W4)as(Reg & Cold & Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(copy_warm,u4)(proj1 M4)eq_refl _ _ E5)
(fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O) _ Cold Cache).
intros world _ (Front & _) addr Lo Hi.
assert(Base:runtime_message_tables u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88) addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
Qed.
End Account.
End QdA0.

Module QdA1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu QZ7 Q1G QbgF QpA Qnc Qel QY QT Qxe Qig Qa8c QZ Qcq QEs Qa4 Qlo QbC QqL QQ QcQ Qea QqO Qxu Qab Qan QJ Qbt Qag Qamz Q7Y QN QpO QeH QG QgD Qad Qao Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import QblU Qct Qd0 Qby.
Import QtJ Qr1 Qa8E Qdw Qdp Qlp Qam Qad.
Import QcfV QaWS QbBo QnX Qc9 Qah Qc1 Qqk QaH Qik Qa6a.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma ordinary_copy_expand (start x t o:S) root stack tail l (builder:Qas.builder_region) a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached QG.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Ready x ->Ready t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).

assert(All:forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
}
intros (W & C);split.
2:{ pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x t hp M Ptr Dom Be
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(expand_body,u)(proj1 M)eq_refl _ _ Body) _ C).
split;[exact All|exact Low]. }
exact(account_older bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be All Low (proj1 Sz) W).
Qed.
End Account.
End QdA1.

Module QdA2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu QZ7 Q1G QbgF QpA Qnc Qel QY QT Qxe Qig Qa8c QZ Qcq QEs Qa4 Qlo QbC QqL QQ QcQ Qea QqO Qxu Qab Qan QJ Qbt Qag Qamz Q7Y QN QpO QeH QG QgD Qad Qao Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import HostMemory.
Import QblU Qct QaO3 QlY Qa7 QeR Qbt.
Import QtJ Qr1 Qa8E Qdw Qdp Qlp Qam Qad.
Import QcfV QaWS QbBo QnX Qc9 Qah Qc1 Qqk QaH Qik Qa6a.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let CacheLive:=QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\CacheLive s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Context (h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack ((ev,rec)::tail).
Definition copy_end_ready (x:S):=
rj_inv h ev rec tail l bs tx msg fence first x /\placed_frame_buffer x ev /\Ready x.
Lemma ordinary_buffer_end (x z:S) args p ls rt r:
mapped x ->copy_end_ready x ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->copy_end_ready z.
Proof.
intros Mx (J & Buf & Cell) Span En Body Flow;pose proof(proj1 Mx)as Cy.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Buf as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1(proj1(proj1 J)))as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(rj_window_write x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(buffer_fields_transfer x z ev _ _ Buf).
+ now rewrite G.
+ intros i I;unfold gas_cell;apply High;unfold buffer_offset in I.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room x z Mx
(conj G(conj D(conj B Low))) (proj1(proj1(proj1 Jz))) Cell).
Qed.

Lemma ordinary_copy_end (x z:S) r:
mapped x ->copy_end_ready x ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H (I & Fp & K);pose proof(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(buffer_data_transfer s t ev E Fp)(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room s t Ms
(conj(f_equal snd E)(conj D(conj H (fun a _=>f_equal (fun mem=>mem a) (f_equal fst E:memory t=memory s))))) (proj1(proj1(proj1 It))) K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).

assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u /\P u /\memory_globals y=memory_globals u /\memaddrs y=memaddrs u /\be y=be u).
assert(Shift:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0 (w & Mw & Pw & Ew & Dw & Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u (w & Mw & Pw & Ew & Dw & Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I & Fp & K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(mapped_preserved _ _ _ _ Body Mu)|split;[|auto]].
exact(ordinary_buffer_end u y args p ls rt o Mu
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->launch_flow r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(checked_effects_sound copy_guard x Lift Shift Allow Calls M copy_guard Check x o t
(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl))))) E Flow). }
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I & Buf & K).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(checked_stack_keep y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(buffered_phrase copy_pc y z ev rec 3 r CheckPC My Fr (conj(proj1(proj1(proj1 I)))Buf) R Lf))|].
exact(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.
End QdA2.

Module Qc1s.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qpu QZ7 Qa8b Qa5F QaXI QaY6 Q1G Qbz4 Qas QY QT QU Qm6 Qpy Qig QWp Qap QZ Qcq Qak Qa4 Qlo QqL Qom QaRU QQ QcP Qa6 QcQ Qab Qai Qan QJ Qag Qamz QcfI QcfJ QbJx Q7Y Qbx Qaa QN QG QgD Qaz Qao Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import QcFR QcFS QcFT Qct Qas.
Import Qb6W QWp Qd5 Qa6 Qaz.
Import QrJ.
Import Qag QeH Qby.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QdZ Qpu QlA QanF Q0k QaAK QVW QaA6 Qas Qel QU Qm6 Qpy Qav Qap QZ Qaq Qcj Qak Qmg Qi5 Qa4 QbC QqL QgM QQ QcP QcQ Qea Qab Qai Qct QJ QhL Qac QaHy Qa6a Qaa QaQ QN QpO QG Qxl QsN Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import QtJ Qr1 Qa8E Qdw Qdp Qlp Qam Qad.

Import QaZy Q33 QgK QaW Qaw Qbn QdJ QgP Qap Qak QT.
Import Qb6X QblU QaO5.
Import QcfV Qc1r QnX QdA0 QdA1 QdA2.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.



Theorem ordinary_copy_handler input ctxt s0 k lower h root stack tail l aa ak fb z0 r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start fb h ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

fb=function_body guestFn_op_extcodecopy ->copy_ready h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z0) ->finish_or_error r ->lower<=clock z0 ->
let G:=QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Ready h /\G h) ->Ready z0 /\G z0.
Proof.

intros D start U P Nib Sp Pl Bounds Order Early (out & Init & Path) Room Sub -> Copy Buf Bh Run Good Low G Rh.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Init Path)as Root.
set(fb:=function_body guestFn_op_extcodecopy)in *.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).

destruct(ordinary_copy_charge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k copy_after_warm h z0 r lower root stack tail l builder aa ak
D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ exact(proj2 Done). }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(ordinary_copy_expand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
destruct(copy_expand_reads start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(bal_inv_frame h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(FnCode:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D CodeSite U P ltac:(lia) Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(ext_high_record input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D CodeSite U P ltac:(lia) Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(light_ext_code_target input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia) Sponge Fr Gap Q RM Idx Order Kaddr (or_introl(conj Hi Fit)) Body)as((_ & Bz) & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Code:writer_seen fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;apply HighZ.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }

pose proof(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec y en Frame WatchY)as WatchEn.
assert(O:under_output start (function_body guestFn_ext_code_of) en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path In)). }
pose proof(ready_external_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub
CodeSite ltac:(lia) Ben Kaddr Body (proj1 WatchEn))as ReadyZ.
pose proof(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en z v lower _ D O U P ltac:(lia) Nib Sp Pl Early Kaddr Hi Fit Body
(conj(proj1(proj2(proj1(proj1 WatchEn))))(proj2 WatchEn)))as Gz.
pose proof(conj ReadyZ (proj2 Gz))as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(copy_ready_span h ev rec Mh Fr Gap (proj1(proj1(proj1(proj2 Bh)))) Buf Copy h eq_refl
(seen_journal_cells h ev (proj1 Mh) Warm Code) u Next site args w Here AtCall Bw). }

destruct(ordinary_copy_end bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room h root stack tail l N u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(rj_frame z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz
(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec z u eq_refl WatchZ)))
Span Tail Good)as(_ & _ & Field).
exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec fin z0 (eq_trans F Ft) Field).
Qed.
End Account.
End Qc1s.

Module QcF4.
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
Import QPg QdZ Qbl QaVy QJb QaO3 Qan3 QaEp QaRB QY QT QU QBA Qee QfD Qh3 Qdm QBz Qvv QAu QaT QZ Qaq QKU Qak Qtm QSC QaE Qa4 Qlo Qlr Qavi QQ Qa6 QPs QbO Qab QaN QJ Qg2 Qac Qag QVA QlY QmC QN QEg Qa7 QG QaF Qqd Qaz Qbv Qjt Qae.
Import Q7Y QbYB QaH.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Import Qit Qah Q5Y Qur QbM QaK QQ QaR QaN Qer Qac QtJ Qwm Qlp Q5X Qdw Qhg QBT QN QaF Qad Qbk Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QavP Qb1 QdF QbA QbF Qmq QcY QiR QaB Qct Qaa Qaf Qac Qae Qaq QaF QaN.
Import QmD.
Import HostMemory.
Import Q38 QpM QnX Qik QF0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaWS QcP.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

 
Lemma ordinary_routed_cache (a out:S) ev rec op name body:
(exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP guest_table name=Some([], (body,One)) ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall h y r,reached frame_dispatch_call a body h ->
state_frame h=state_frame a ->evaluate(body,h)=(r,y) ->finish_or_error r ->
lower<=clock y ->G h ->startup_stack y ev rec /\G y) ->
evaluate(frame_dispatch_call,a)=(None,out) ->lower<=clock out ->G a ->G out.
Proof.
intros Route Lookup Fetch M Fe Gap Low Body Call Time Live.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry frame_dispatch_call a a out _(proj1 M)(reached_root _ _) Fetch Call)as Dispatch.
set(P:=fun x:S=>startup_stack x ev rec /\G x).
assert(Pcl:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF (St & R);split;[change(startup_stack(state_frame y)ev rec);now rewrite SF|exact(move x y SF R)]. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen frame_dispatch_call a en z op _ _ ret Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen frame_dispatch_call a en z op _ _ exn Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(move z (set_locals(locals a)z) eq_refl (proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Rz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
pose proof(proj1(proj1 Rz))as(hp & os & fs & warm & Ptr & _).
apply(move u out End).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room entry u hp Mz Ptr Dom Byte _ _ (move z entry eq_refl Rz)).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry) (proj1 Mz) eq_refl _ _ Exec).
+ split;[exact Keys|intros p Bound;apply Words;lia].
Qed.
End Driver.
End QcF4.

Module QcF5.
Import Qit.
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
Import QiY QaVA QaBD Qh3 Qdm Qap QaT Qaq Q33 QKU Qak Qi5 Qlo QNH QQ QcP QbO Qab Qaf7 Qagr QawH Qai QJ Qag QaHy Q7Y QadO Qaa QaQ QN Qam QpO QaFY QG Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaZy Qbfw QT5 QrJ Qaw Qbn Qas Qdw Qdp QdJ Qawo QtJ Qlp Qxl Qaz Qim Qct Qa4 Qd5 Qac Qdm.

Import QbJG QaWS Qb62 QnX Q38 Qqk.
Section Self.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.

Theorem ordinary_selfbalance_handler input ctxt s0 k lower (h t:S) ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
under_output start (function_body guestFn_op_selfbalance) h ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
executing_stack_state h ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
let CacheLive:=QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(caller_table_links h /\CacheLive h) ->evaluate(function_body guestFn_op_selfbalance,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
executing_stack_state t ev rec /\(caller_table_links t /\CacheLive t).
Proof.
intros D start builder U P (out & Init & Path) Nib SpongePl Pl (BL & LB & BA & AT & AF) GapKey St Fr Gap Ix T CacheLive Rh Body Good Low.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Mh.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Own:owns packet bytes)by(apply Cover;right;auto).
destruct T as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & CapEnd & _).
change(w2n heap_limit)with scratchStart in Cap;lia. }

refine(selfbalance_fee_body _ h h t ev cm target r
(fun x=>executing_stack_state x ev rec /\(caller_table_links x /\CacheLive x)) (reached_root _ _) Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q))) _ _ _ (conj St Rh) Body Good).
- intros x y Eq (Stx & Rx);split.
+ change(executing_stack_state(state_frame y)ev rec);now rewrite Eq.
+ split.
* exact(Qit.caller_table_links_frame x y Eq (proj1 Rx)).
* exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x y Eq (proj2 Rx)).
- intros stmt x y o fuel Check Mx (Stx & Rx) Step Flow.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr (proj1 Stx) Step Flow)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom & _ & Bt & _).
split.
+ assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(below_slot x ev rec _ Fr Gap Stx L)as(Clear & _ & Cell).
exact(proj1(phrase_cell stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+ pose proof(proj1(proj1(proj2 Rx)))as(hp & os & fs & wm & H & _ & Max & _).
assert(K:forall i,List.In i catalog_opcode_keys ->FLOOKUP(globals y)i=FLOOKUP(globals x)i).
{ intros i I;apply Keys;apply in_or_app;now right. }
split.
* refine(proj2(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
Mx Own Room Dom Bt H K _ (conj(proj1(proj2 Rx))(proj1 Rx)))).
intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
* refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Own Room x y hp Mx H Dom Bt (stack_phrase_ws stmt x y fuel o Check Mx Step Flow) _ (proj2 Rx)).
split;[exact K|exact W].
- intros en z v Site (mid & Fee & Eq) Arg Q Get.
pose proof(balance_fee_outer h mid en ev Mh (proj1(proj1 St)) Fr Fee Eq)as Outer.
pose proof Outer as(Dom & B & Keys & Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h en
(conj A Ix) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_ & Live & _ & Reads).
pose proof(proj2(outer_effect h en ev bs pl rows n bo arr tx log builder msg fence first (proj1 Ix) Outer))as Pass.
pose proof(readable_key_reads bs tx msg fence first en target
(readable_key_regions bs tx msg fence first h en target Pass Key) Reads)as Query.
assert(Phase:readable_phase true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(indexed_low_read en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(executing_scratch_ptr en ev rec(proj1 Q))as(sp & Sp & SpBound & Cap).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Body Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)
by(intros x X;exact(readable_account_high input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia) ltac:(lia) U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_introl eq_refl)).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_introl eq_refl))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(get_account_returns_scratch en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(executing_stack_high_keys en z ev rec Fr Gap Gk High (proj1 Q))as Stack.

split;[exact Stack|].
assert(O:under_output start (function_body guestFn_get_account) en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Site)). }
exact(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia) ltac:(lia) O Hit Get ltac:(lia) Room Cover Arg GapKey ltac:(lia)
(readable_key_regions bs tx msg fence first h en target Pass Key) (proj2 EnIx) (proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.
End QcF5.

Module Qc1t.
Import Qc1r Qh4.
Import Qb6W QWp Qd5 Qa6 Qaz.
Import QrJ.
Import Qag QeH Qby.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QdZ Qpu QlA QanF Q0k QaAK QVW QaA6 Qas Qel QU Qm6 Qpy Qav Qap QZ Qaq Qcj Qak Qmg Qi5 Qa4 QbC QqL QgM QQ QcP QcQ Qea Qab Qai Qct QJ QhL Qac QaHy Qa6a Qaa QaQ QN QpO QG Qxl QsN Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import QtJ Qr1 Qa8E Qdw Qdp Qlp Qam Qad.

Import QaZy Q33 QgK QaW Qaw Qbn QdJ QgP Qap Qak QT.
Import Qb6X QblU QaO5.
Import QcfV Qb62 QnX.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.


Theorem ordinary_balance_handler input ctxt s0 k lower h root stack tail l aa ak fb z r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start fb h ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(fb=function_body guestFn_op_balance \/fb=function_body guestFn_op_extcodehash \/fb=function_body guestFn_op_extcodesize) ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z) ->finish_or_error r ->lower<=clock z ->
let Live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Ready h /\Live h) ->Ready z /\ Live z.
Proof.
intros D start U P Nib Sponge Pl Bounds Early (out & Init & In) Room Sub Kind Bh Run Good Time Live Rh.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Core:forall en t v a b,
reached fb h (function_body guestFn_get_account) en ->
reached QG.entry_call start (function_body guestFn_get_account) en ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),t) ->
(Ready en /\Live en) ->Ready t /\Live t).
{ intros en t v a b Site Root Low Inv Key Body (Re & Ce).
assert(Origin:under_output start (function_body guestFn_get_account) en)
by exact(ex_intro _ out(conj Init(Qaa.reached_trans _ _ _ _ _ _ In Site))).
split.
- exact(ready_balance_getter bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia) ltac:(lia) ltac:(lia) Origin Room Sub Root Low Inv Key Body Re).
- pose proof Inv as(N & Ien & _ & Ix & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t v _
D U P Nib Sponge Pl ltac:(lia) ltac:(lia) Origin Root Body Low Room Sub Key ltac:(lia) ltac:(lia)
(or_introl(or_intror(conj Hi Fit))) Ix (proj1(proj2(proj1 Re))) Ce)). }
destruct Kind as[->|[->| ->]].
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ bal_tail bal_charge false h z r lower root stack tail l _ aa ak
D op_balance_shape (proj1 account_tails_checked) account_charge_checked Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time Core).
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ Qpu.hash_tail bal_charge false h z r lower root stack tail l _ aa ak
D op_extcodehash_shape (proj2 account_tails_checked) account_charge_checked Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time Core).
- refine(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ size_tail size_charge true h z r lower root stack tail l _ aa ak
D op_extcodesize_shape (proj1 size_checks) (proj2 size_checks) Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time _).
intros en t v a b Site Root Low Inv Key Body (Re & Ce).
assert(Origin:under_output start (function_body guestFn_ext_code_of) en)
by exact(ex_intro _ out(conj Init(Qaa.reached_trans _ _ _ _ _ _ In Site))).
pose proof(proj1(proj1 Ce))as(hp & os & fs & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
assert(Order:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
split.
+ exact(ready_external_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early Origin Room Sub Root Low Inv Key Body Re).
+ pose proof Inv as(N & Ien & _ & Ix & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en t v lower _ D Origin U P Low Nib Sponge Pl Early Key Hi Fit Body (conj(proj1(proj2(proj1 Re))) Ce))).
Qed.
End Account.
End Qc1t.

Module Qb63.
Import Qc1s BBCopy Qcq Qh4 Qa6.
Import QaK.
Import Qit.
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
Import QiY QaVA QaBD Qh3 Qdm Qap QaT Qaq Q33 QKU Qak Qi5 Qlo QNH QQ QcP QbO Qab Qaf7 Qagr QawH Qai QJ Qag QaHy Q7Y QadO Qaa QaQ QN Qam QpO QaFY QG Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaZy Qbfw QT5 QrJ Qaw Qbn Qas Qdw Qdp QdJ Qawo QtJ Qlp Qxl Qaz Qim Qct Qa4 Qd5 Qac Qdm.

Import QbJG QaWS Qb62 QnX Q38 Qqk.

Import Qgu QcQ QcF4 QcF5 QLx QEg.


Import Qpu Qc1t Qr1.

Definition ordinary_balance_entry (pre:S) bs pl rows n bo arr tx log buf dir msg fence first owns :=
caller_table_links pre /\covered_reads dir (w2n arr+128) (w2n tx) owns pre /\
exists root stack ev rec tail l aa ak,
bal_inv pre root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak pre.

Theorem ordinary_balance_dispatch input ctxt s0 k lower (pre a b:S) op bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
under_output start frame_dispatch_call a ->mapped a ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n bo ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
state_frame a=state_frame pre ->
ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns ->
banked_buffer_head start pre ->(op=60 ->copy_ready a) ->
(op=60 \/(op=49 \/op=63 \/op=59)) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start U P (out & Init & Reach) M Nib Sponge Pl Bounds Key Base Room Equal
(Links & Covered & root & stack & ev & rec & tail & l & aa & ak & Inv) Bank Copy Byte Fetch Call Time G Ga.
pose proof Inv as(Nest & ( (X & _) & _) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In op simple_ops)by(destruct Byte as[->|[->|[->| ->]]];cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec op _ _ (simple_route op Simple)(simple_fn op Simple) Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
pose proof(bal_inv_frame pre pre h root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak E Inv)
as(N & (Xh & Res & _) & Handles).
pose proof(caller_table_links_frame pre h E Links)as L.
pose proof(covered_same dir (w2n arr+128) (w2n tx) owns pre h E Covered)as C.
pose proof Bounds as(_ & _ & BA & _).
destruct Byte as[IsCopy|Byte].
{ subst op.
destruct Bank as(e & d & rest & rt & st & ((Act & _) & _) & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 X))as Act0;unfold active_child in Act,Act0;rewrite Act0 in Act;injection Act as <-.
assert(Bf:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);now rewrite E).
assert(Cp:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Frame.
apply(Copy eq_refl);change(active_child(state_frame h)child)in A;now rewrite Frame in A. }
pose proof(proj1(proj1 Gh))as(hp & os & fs & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
pose proof Bounds as(_ & _ & _ & AT & _).
assert(Order:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
destruct(ordinary_copy_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds Order ltac:(lia)
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At))) Room Base eq_refl Cp Bf
(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles)) Body Good Low
(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh))) Gh))as((_ & Stack) & Post).
exact(conj Stack Post). }
assert(Kind:function_body(simple_decl op)=function_body guestFn_op_balance \/function_body(simple_decl op)=function_body guestFn_op_extcodehash \/function_body(simple_decl op)=function_body guestFn_op_extcodesize)
by(destruct Byte as[->|[->| ->]];[left|right;left|right;right];reflexivity).
destruct(ordinary_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds ltac:(lia)
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At))) Room Base Kind
(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles)) Body Good Low
(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh))) Gh))as((_ & Stack) & Post).
exact(conj Stack Post).
Qed.
End Qb63.

Module QbZq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc1 Qd5 QbF Qcq Qeq QaR QcQ QJ Qg2 Qac QJJ QauH Qi0 QaH QN.
Import Qc0j Qrz QMx Qqa Qra QLx Qdp QNH Qaz QiY Qap QaQ Qai.
Open Scope N_scope.

Import HostMemory.
Import Qb63 QaK QoC Qr1 QtK QxZ Qdl Qb1.
Local Opaque evaluate guest_table guestAst.

 
Lemma ordinary_account_entries (start head pre:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf dir msg fence first owns (Live:state 64 HostMemory.HostMemory->Prop):
Qb1.driver_prefix head pre ->Live pre ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live pre ->
receipt_root_query head msg owns ->
runtime_tables_owning pre bs tx msg fence first owns ->
covered_reads dir (w2n arr+128) (w2n tx) owns pre ->
(caller_table_links pre /\forall ev,active_child pre ev ->readable_target bs tx msg fence first pre ev) /\
ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns.
Proof.
intros Prefix LiveHere (((ev & rec & tail & root & stack & X & Nest & Spill & _) & Keys) &
(Full & Pack & Owned & _) & Targets & Journal) Query Rt Covered.
destruct(Journal Prefix LiveHere pre eq_refl)as(_ & _ & _ & _ & (e & r & aa & ak & _ & _ & _ & Links) & Core & Caller & _).
pose proof Links as((EvA & CurA & _) & T & _).
pose proof(proj1 X)as(Ev & Cur & _).
unfold active_child in EvA,Ev;rewrite Ev in EvA;injection EvA as <-.
rewrite Cur in CurA;injection CurA as <-.
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
split.
- split;[exact Caller|].
intros child H;unfold active_child in H;rewrite Ev in H;injection H as <-.
destruct(classic(saved_target pre ev rec tail))as[Saved|Fresh].
+ exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
+ exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Fresh)).
- split;[exact Caller|split;[exact Covered|]].
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
exists root,stack,ev,rec,tail,l,aa,ak.
exact(conj Nest(conj(conj Xi(conj(proj2 AllRes ev rec tail Chain)(fun _ _=>eq_refl)))
(conj Links(handles_from_core pre _ _ _ _ _ _ _ _ _ _ _ _ T Core)))).
Qed.
End QbZq.

Module QcqJ.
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
Import QlA Qcx QhU QhY Qas QpJ Qyb Qac Qkf QnH QpP QaEw Qhf Qad.
Open Scope N_scope.


Import QWC Qli QpM Q8T QkF Qc1 QaQ Qar Qam Qaz QaE Qhq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma ordinary_cache_motion (start s t:S) bs pl rows n bo arr tx log buf msg fence first packet frames:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->
w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
process_cache_exit start s bs arr tx msg fence first packet ->
preserves_regions s t bs tx msg fence first ->
cache_motion s t ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Low BA AT MP Ws
(world & item & owns & bytes & Fence & _ & Owned & Size & Work & _ & Live & Gap & Old & Group)
Pass Motion ((w & next & Loc & Place & New & NewGroup) & Journal & _).
pose proof Live as(_ & _ & _ & _ & _ & Name & _).
pose proof New as(_ & _ & _ & _ & _ & Name' & _).
rewrite Ws,Name in Name';injection Name' as <-.
split.
{ exists world,next; exact(conj Loc(conj Place(conj New(conj (Journal _ _ New) NewGroup)))). }
pose proof Group as(hp & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
specialize(Motion hp world item next H Live New).
destruct(Pass _ Group)as(more & T & Incl).
pose proof(join_reservations t bs tx msg fence first _ _ T NewGroup)as Joined.
exists world,next,(fun b k=>more b k \/cache_ownership world next bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b k),bytes.
refine(conj (or_introl(Incl _ _ Fence)) (conj _ (conj (or_introl(Incl _ _ Owned)) (conj Size
(conj Work(conj Place(conj New(conj _ (conj _ Joined))))))))).
- intros b len Seg;exact(proj2(proj2(Loc b len Seg))).
- intros b len Seg.
assert(C:forall c k,instance_segments item c k ->segment_apart bs (w2n arr+128-w2n bs)c k).
{ intros c k Sg;specialize(Gap c k Sg);unfold segment_apart;lia. }
pose proof(Motion bs (w2n arr+128-w2n bs) Low ltac:(lia) ltac:(lia) C b len Seg)as Apart.
unfold segment_apart in Apart;lia.
- intros b len Seg Upper;split;[|right;right;right;exact Seg].
destruct(Bounds _ _ Owned)as(Plo & _ & Phi).
assert(C:forall c k,instance_segments item c k ->segment_apart packet 96 c k).
{ intros c k Sg;destruct(Gap c k Sg)as[Early|Late].
- right;lia.
- pose proof(proj1(Old c k Sg Late))as Sep;unfold segment_apart in *;lia. }
pose proof(Motion packet 96 Plo ltac:(lia) ltac:(lia) C b len Seg)as Apart.
unfold segment_apart in *;lia.
Qed.
End QcqJ.

Module QcqK.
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
Import QlA Qcx QhU QhY Qas QpJ Qyb Qac Qkf QnH QpP QaEw Qhf Qad.
Open Scope N_scope.


Import QWC Qli QpM Q8T QkF Qc1 QaQ Qar Qam Qaz QaE Qhq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaAS QxE Qrl Qim.
Lemma ordinary_pin_return (start a b:S) bs pl rows n bo arr tx log buf msg fence first packet:
launch_preserves_pins a b bs pl rows n bo arr tx log buf msg fence first ->
preserves_regions a b bs tx msg fence first ->
creation_cache a bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start a bs arr tx msg fence first packet ->
creation_cache b bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start b bs arr tx msg fence first packet.
Proof.
intros (ws & kb & X & Bundle & Keep) Pass
(world & item & Loc & _ & Live & Journal & Group)
(u & q & owns & bytes & Fence & Gap & Owned & Size & Work & _ & L & Clear & Other & Tables).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp & Pin).
pose proof(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp a Pin))as At.
destruct(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp b (Keep stamp Pin))
as((_ & next & addr & rows0 & (Place & Prefix) & _) & New).
destruct(live_cache_unique a u q world item L Live)as(-> & ->).
destruct(live_cache_unique a ws (fst stamp) u q At L)as(-> & ->).
destruct(Pass _ Group)as(more & T & Incl).
split.
- exists ws,(fst stamp);exact(conj Loc(conj Place(conj New(conj Journal
(runtime_subset b bs tx msg fence first _ _ T Incl))))).
- destruct(Pass _ Tables)as(wide & R & Sub).
exists ws,(fst stamp),owns,bytes.
exact(conj Fence(conj Gap(conj Owned(conj Size(conj Work(conj Place(conj New(conj Clear(conj Other
(runtime_subset b bs tx msg fence first _ _ R Sub)))))))))).
Qed.
End QcqK.

Module QcqL.
Import Qvf QaFH QFm QQ2.
Import Qb6R.
Import QbTz.
Import Qb6S Qjf.
Import Qb6T QUD QsZ QQJ.
Import Qb6U.
Import QpP QbZn Qv8.
Import QNH Qb6V QMx QiY QcT.
Import Qb6Y Qcq.
Import Qh4 Qa6.
Import Qa4.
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
Import Qit QmQ QsA Qas QU Qd5 Qde Qdm Qiy QaT Qbf QbF Qdl QaK QAR QbA QaR QcQ QxZ Qer QFz Qct QJ Qac Qag QaMc Qii QadD QtJ QoC QmD QtK Qdw Qhg QN Qam Qar QG QbD Qad Qdp Qae.
Import Qtm Qaz.
Import QBa BBCopy Qcq.
Import QblR Qv8 QpP.
Import QblS QvH QiY QMx Qqa Qrz Qaw QaQ QaE QLx Qags Qak.
Import Qbjr QgU QjH Qpj Qab QQ.
Import Qaq Q6Z Qnh.
Import QVa Qb6Z QrJ Qpu QdJ Qap QgM.
Import Qr1.
Import QU0 QbN4 Qdv Qav Qai.
Import Qbn Qaa.
Import QaF5 QCj Qm9.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import Qim.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 QjH QgU QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qag QSd QWY QLb QBa QtJ QGF QoC QmD QNY QGf QJJ QW3 QYT QQD Qqa Qrz Qqt Qdw Qdx QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QSp Qnh QOu.
Import QnG QLs.
Import Qhu Qqi QLZ.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QBA Qtm QSC QbJA QUQ QaF5 QAu Qags QG Qaq Qaz QaE Qac QdM.
Import SourceSemantics.

Import QcqJ Qmi Qh3 Qc1 Qdl Qdm QnX Q38 Qayn Qavk QbqZ QaF1 QaF3 QaF2 QvH Qik Qah QtK QWC QJJ QLZ QlA QOt Qi0 Qhf Qiy Qavd QcQ Qv8 Qaql Qbfi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qhg QaAS QcqK QaAs Qfm QaF QaN QiR QcY Qaj.
Definition ordinary_launch_path (head pre a b:S) lower:=
exists pc,let y:=leave_dispatch(dec_clock pre)b pc in
evaluate(frame_iteration,dec_clock pre)=(None,y) /\enters_loop frame_guard y=true /\
lower+1<=clock y /\a=frame_call_state(before_selection(dec_clock pre))pc /\
eval(dec_clock pre)(gas_load(strlit "ev")0)=Some pc /\
forall j,~cleanup_step(dec_clock pre)y j.

Lemma ordinary_launch_pins input ctxt s0 k lower (head pre a b:S) bs pl rows n bo arr tx log buf msg fence first owns (Live:S->Prop) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start (lower+1) ->saved_pair_words QG.entry_call start (lower+1) ->
receipt_root_query head msg owns ->
launch_storage_ready start (lower+1) ->
(forall p len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first p len ->owns p len) ->
Qb1.driver_prefix head pre ->enters_loop frame_guard pre=true ->
ordinary_launch_path head pre a b lower ->
Live pre ->payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live pre ->
storage_chains bs pl rows n bo arr tx log buf msg fence first pre ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->List.In(w2n op)launch_bytes ->
runtime_tables_owning pre bs tx msg fence first owns ->
runtime_tables_owning b bs tx msg fence first owns ->caller_table_links b ->
launch_preserves_pins a b bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Init U P Query Launch Base Prefix On (pc & Iter & Again & High & -> & Pc & NC)
AtHead Head Storage Site Fetch Run No Writer Byte Pre Post Links.
set(y:=leave_dispatch(dec_clock pre)b pc)in *.
destruct(source_work_total statement_steps frame_iteration(dec_clock pre))as(j & W).
set(R:=fun x:S=>runtime_tables_owning x bs tx msg fence first owns /\caller_table_links x).
assert(Tables:forall x,R x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links x).
{ intros x (T & L);exact(conj T(conj(runtime_subset x bs tx msg fence first _ _ T Base)L)). }
destruct Head as(Bank & Packet & Targets & Journal).
destruct(Journal Prefix AtHead pre eq_refl)as(_ & _ & _ & _ & _ & _ & Caller & _).
assert(Old:protected_driver start bs pl rows n bo arr tx log buf msg fence first pre).
{ destruct Packet as(F & B & O & Order);exact(conj F(conj B(conj O(conj Order Storage)))). }
assert(H:payment_active_head start head bs pl rows n bo arr tx log buf msg fence first R pre).
{ exact(conj Bank(conj Packet(conj Targets(fun p _=>Journal p AtHead)))). }
assert(Final:R y)by(exact(conj (preserve_reservations_frame b y bs tx msg fence first eq_refl owns Post)
(caller_table_links_frame b y eq_refl Links))).
exact(proj2(proj2(dispatch_launch_motion input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns R
D Init U P Query Tables Launch pre y j Prefix On Iter Again High W (conj Pre Caller) Final Old H
pc b op (NC j) Pc Site Fetch Run eq_refl No Writer Byte))).
Qed.
End QcqL.

Module QaE8.
Import QcqK QaAS.
Import Qvf QaFH QFm QQ2.
Import Qb6R.
Import QbTz.
Import Qb6S Qjf.
Import Qb6T QUD QsZ QQJ.
Import Qb6U.
Import QpP QbZn Qv8.
Import QNH Qb6V QMx QiY QcT.
Import Qb6Y Qcq.
Import Qh4 Qa6.
Import Qa4.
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
Import Qit QmQ QsA Qas QU Qd5 Qde Qdm Qiy QaT Qbf QbF Qdl QaK QAR QbA QaR QcQ QxZ Qer QFz Qct QJ Qac Qag QaMc Qii QadD QtJ QoC QmD QtK Qdw Qhg QN Qam Qar QG QbD Qad Qdp Qae.
Import Qtm Qaz.
Import QBa BBCopy Qcq.
Import QblR Qv8 QpP.
Import QblS QvH QiY QMx Qqa Qrz Qaw QaQ QaE QLx Qags Qak.
Import Qbjr QgU QjH Qpj Qab QQ.
Import Qaq Q6Z Qnh.
Import QVa Qb6Z QrJ Qpu QdJ Qap QgM.
Import Qr1.
Import QU0 QbN4 Qdv Qav Qai.
Import Qbn Qaa.
Import QaF5 QCj Qm9.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import Qim.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 QjH QgU QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qag QSd QWY QLb QBa QtJ QGF QoC QmD QNY QGf QJJ QW3 QYT QQD Qqa Qrz Qqt Qdw Qdx QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QSp Qnh QOu.
Import QnG QLs.
Import Qhu Qqi QLZ.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QBA Qtm QSC QbJA QUQ QaF5 QAu Qags QG Qaq Qaz QaE Qac QdM.
Import SourceSemantics.

Import QcqJ Qmi Qh3 Qc1 Qdl Qdm QnX Q38 Qayn Qavk QbqZ QaF1 QaF3 QaF2 QvH Qik Qah QtK QWC QJJ QLZ QlA QOt Qi0 Qhf Qiy Qavd QcQ Qv8 Qaql Qbfi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition ordinary_storage_entry (start head pre:S) bs pl rows n bo arr tx log buf dir msg fence first
(owns:word 64->N->Prop) (Live:S->Prop):=
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live pre /\
storage_chains bs pl rows n bo arr tx log buf msg fence first pre /\
receipt_root_query head msg owns /\
exists sel,covered_reads dir (w2n arr+128) (w2n tx) sel pre /\
cache_clear_of sel pre /\forall p len,sel p len ->owns p len.

Theorem ordinary_storage_dispatch input ctxt s0 k lower (head pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call a ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
Qb1.driver_prefix head pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
state_frame a=state_frame pre ->driver_stack_placed a ->
((w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)launch_bytes) ->
(List.In(w2n op)launch_bytes ->runtime_tables_owning b bs tx msg fence first owns ->caller_table_links b ->
launch_preserves_pins a b bs pl rows n bo arr tx log buf msg fence first) ->
(w2n op=85 ->forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->store_memory lower a ev rec) ->
(w2n op=255 ->forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->destruct_fields a ev rec) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
ordinary_storage_entry start head pre bs pl rows n bo arr tx log buf dir msg fence first owns G ->
G a ->G b.
Proof.
intros D start M Site U P Out Nib Sp Pl Bounds Gap Base Room Prefix On Cut Eq Stack Kind Launch Writes Fields Fetch E Time G
(Heads & Storage & Query & sel & ReadSel & Clear & Pick) Live.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre (eq_sym Eq) Live)as Pre.
pose proof Heads as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & Order0) & (Targets & _) & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
pose proof(Journal Prefix Pre a Eq)as(Tables & Sponge & Bl & End & Warm & Core & Caller & Jname & Jcap).
pose proof Warm as(e & r & aa & ak & _ & _ & _ & Links).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(proj1(proj1 Pre))as Rt.
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Fresh].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg pre ev rec tail Targets Chain Fresh)). }
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(executing_stack_floor pre ev rec X)as Small.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(Order:storage_key_order bs tx).
{ pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & SizeM & First & _).
split;[apply block_key_above_record|];lia. }
assert(Handler:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
payment_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a op lower).
{ intros wide Incl.
destruct Kind as[Byte|Start].
2:{ assert(Cases:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/ (w2n op=244 \/w2n op=250)).
{ unfold launch_bytes in Start;cbn[List.In]in Start;intuition congruence. }
destruct Cases as[Paid|[Paid|Quiet]].
{ pose proof(registered_creation_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space (proj2 Links) U P
BufA (readable_target_frame bs tx msg fence first pre a ev Eq Target) Paid Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold payment_handler.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_create")=function_body(opcode_decl 240))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_create2")=function_body(opcode_decl 245))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(registered_paid_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space (proj2 Links) U P
BufA (readable_target_frame bs tx msg fence first pre a ev Eq Target) Paid Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold payment_handler.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_call")=function_body(opcode_decl 241))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_callcode")=function_body(opcode_decl 242))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(registered_quiet_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space (proj2 Links) U P
BufA Quiet Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold payment_handler.
destruct Quiet as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_delegatecall")=function_body(opcode_decl 244))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_staticcall")=function_body(opcode_decl 250))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
}
destruct Byte as[IsSload|[IsStore|IsDestruct]].
- assert(Fetch84:eval a frame_opcode_fetch=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
unfold payment_handler;rewrite IsSload;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter At Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_sload")=function_body guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(registered_load_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
ws dir floor packet stop wide sel D Site Fetch84 E Xa Fr Space (proj2 Links) U P Time BufA Old
Caller (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Gap Bounds Room (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
call z res At eq_refl Run Good Reg)as(St & Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )].
- assert(Fetch85:eval a frame_opcode_fetch=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
unfold payment_handler;rewrite IsStore;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter At Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_sstore")=function_body guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(registered_store_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
((ev,rec)::tail) ws dir floor packet stop wide sel D Site Fetch85 E Xa Fr Space (proj2 Links) U P
Caller (readable_target_frame bs tx msg fence first pre a ev Eq Target) Time Bl Gap End Old
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl call z res At eq_refl Run Good Reg)as(Rz & St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(Fetch255:eval a frame_opcode_fetch=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
unfold payment_handler;rewrite IsDestruct;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter At Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_selfdestruct")=function_body guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(registered_destruct_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch255 E Xa Fr Space (proj2 Links) U P
Caller (readable_target_frame bs tx msg fence first pre a ev Eq Target) Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
call z res At eq_refl Run Good Reg)as(Rz & St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)packet_writers).
{ destruct Kind as[[->|[->| ->]]|Start];try(cbn;tauto).
destruct Start as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];cbn;tauto. }
assert(Transfer:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
runtime_tables_owning a bs tx msg fence first wide ->
registered_heap b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\caller_table_links b).
{ intros wide Incl T0.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a op lower Ma Writer (Handler wide Incl))as Leaf.
exact(proj1(payment_selected_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a b op lower
Fetch Ma (Incl _ _ (Base _ _ (or_intror(conj eq_refl eq_refl)))) Room Leaf E Time
(conj(conj(conj T0(proj2(proj1 Live))) Caller) Stack))). }
assert(Move:preserves_regions a b bs tx msg fence first).
{ intros Q T0;pose proof(join_reservations a bs tx msg fence first owns Q (proj1(proj1 Live)) T0)as Both.
eexists;split;[exact(proj1(proj1(Transfer _ (fun _ _ H=>or_introl H) Both)))|intros;now right]. }
destruct(Transfer owns (fun _ _ H=>H)(proj1(proj1 Live)))as(Reg & Linked).
split;[exact Reg|].
destruct Kind as[Byte|Start].
2:{ exact(ordinary_pin_return start a b bs pl rows n bo arr tx log buf msg fence first packet
(Launch Start (proj1 Reg) Linked) Move (proj1(proj2 Live))(proj2(proj2 Live))). }
assert(Post:storage_head bs pl rows n bo arr tx log buf msg fence first b ((ev,rec)::tail) /\cache_motion a b).
{ destruct Byte as[IsRead|[Store|Destruct]].
- assert(ActiveAt:forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->
steady_live start head bs pl rows n bo arr tx log buf msg fence first G x ->
forall z,state_frame z=state_frame x ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first z).
{ intros x Past _ _ ((Lx & (_ & _ & _ & J) & _) & _) z F.
destruct(J Past Lx z F)as(_ & _ & _ & _ & Act & _);exact Act. }
pose proof(packet_load_step input ctxt s0 k head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(steady_live start head bs pl rows n bo arr tx log buf msg fence first G) D U P ActiveAt
(steady_load start head bs pl rows n bo arr tx log buf msg fence first G lower))as Step.
destruct(Step pre Prefix On ltac:(lia) (conj(conj Pre(conj Heads Storage))(conj Keys Targets)) a b op Eq Site Fetch E Time Move
ltac:(rewrite IsRead;cbn;intuition discriminate) root stack ev rec tail l Nest Chain AllRes Xa Buf IsRead)as(_ & Obs & Keep).
unfold w2w in Fetch;rewrite IsRead in Fetch.
exact(load_storage_head input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Fetch E Move Nest Xa Res Old
(stationary_back a b root stack ev rec tail l Nest Xa Obs Keep)).
- specialize(Writes Store ev rec Entry Fr Space).
unfold w2w in Fetch;rewrite Store in Fetch.
destruct(store_storage_packets input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Core Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old)as(_ & Obs & Keep).
exact(store_storage_head input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old
(stationary_back a b root stack ev rec tail l Nest Xa Obs Keep)).
- unfold w2w in Fetch;rewrite Destruct in Fetch.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
pose proof T as(hp & _ & _ & _ & Ptr & _).
destruct(destruct_storage_head input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch E Time Layout (proj2(proj2(proj2 Links))) (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Jname (Fields Destruct ev rec Entry Fr Space) Bl End Ca Nest Xa Ptr BufA Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(receipt_order_frame pre a Eq Order0)(packet_stack_frame pre a msg Eq Pack)
(packet_owner_frame pre a bs tx msg fence first Eq Owned) Move Old)as(_ & Post & Motion).
exact(conj Post Motion). }
pose proof Bounds as(_ & LB & BA & AT & _).
change(2701132496<=w2n bs)in Sponge.
exact(ordinary_cache_motion start a b bs pl rows n bo arr tx log buf msg fence first packet ((ev,rec)::tail)
ltac:(lia) ltac:(lia) AT Room (run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,a)(proj1 Ma)eq_refl _ _ E)
(proj2(proj2 Live)) Move (proj2 Post)(proj1 Post)).
Qed.
End QaE8.

Module Qc1u.
Import QhY QmQ Qer QVV Qcx Qit.
Import Qaa.
Import Qh3.
Import QU.
Import QT Qih QZ.
Import QaQ.
Import QFm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qm9 BBCopy QaqY QarV QQJ QaIP Qc1 QGm QY QhB Qiy QdR QaT Qdl Qcq QQ QcQ Qab QsZ Qul QJ Qac Qag Qaql Q4j QUD QtK QIC Qhf Qi0 QN QG Qad Qay.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaAL QQJ Qgu QdM Qdm Qaq QaK Qii QrA QcFU QaF5 QbO.
Import lemmas.
Import asm.
Import list.
Import extra.


Import QbN4 Qbfi QnX QpP QaR0 Qkf Qli QkF QkM QTa QhU Qim QpM QtJ Qdw QaH Qas Qaz Qaw Qam Qad Qae QbBo Qq7 Qdp.
Import ListNotations.

Definition ordinary_log_entry (start pre:S)bs tx msg fence first dir:=
caller_table_links pre /\packet_full_head start pre /\receipt_packet_stack pre msg /\
packet_owner pre bs tx msg fence first /\guest_arenas pre /\
history_read_limit pre dir (w2n tx) /\
forall ev rec tail,current_chain pre ev rec tail ->packet_cache_gap msg pre ((ev,rec)::tail).

Theorem ordinary_log_dispatch (start pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (op:word 8) lower:
mapped start ->reached QG.entry_call start frame_dispatch_call a ->
List.In(w2n op)log_bytes ->state_frame a=state_frame pre ->
banked_buffer_head start pre ->ordinary_log_entry start pre bs tx msg fence first dir ->
copy_ready a ->driver_stack_placed a ->
owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n(block_key_address bs) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros M Site In Same Bank (Links & Full & Floor & Own & Arena & Limit & Gap) Copy Stack Owned Room Bound Fetch Call Cut G
(Reg & (world & item & Loc & Placed & Cache & Journal & Group) &
(u & q & more & bytes & Region & MsgGap & Packet & Size & Work & Place & L & Away & Clear & Tables)).
destruct(live_cache_unique a world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)packet_writers)by(destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto).
assert(Transfer:forall wide:word 64->N->Prop,wide packet(w2n stop-w2n packet) ->
runtime_tables_owning a bs tx msg fence first wide ->
registered_heap b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros wide P T.
pose proof(packet_log_handler start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide op lower
M Site In Same Bank Full Floor Own Arena Copy Limit)as Handler.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a op lower Ma Writer Handler)as Leaf.
exact(proj1(proj1(payment_selected_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a b op lower
Fetch Ma P Room Leaf Call Cut (conj(conj(conj T(proj2 Reg))(caller_table_links_frame pre a Same Links)) Stack)))). }
assert(Move:forall X,runtime_tables_owning a bs tx msg fence first X ->runtime_tables_owning b bs tx msg fence first X).
{ intros X T;pose proof(join_reservations a bs tx msg fence first owns X (proj1 Reg) T)as Both.
exact(runtime_subset b bs tx msg fence first X _ (proj1(Transfer _ (or_introl Owned) Both))(fun p k H=>or_intror H)). }
split;[exact(Transfer owns Owned(proj1 Reg))|].
assert(Key:cache_key_apart world item bs /\w2n world+40<=w2n bs).
{ pose proof Cache as(top & _ & _ & _ & _ & _ & (_ & Tab) & _ & Fit & _).
pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold gas_cell in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
split;[|lia].
intros p len [(-> & ->)|Seg];unfold segment_apart;[lia|].
destruct(Loc p len Seg)as([Low|High] & _);lia. }
destruct Key as(Apart & Small).
assert(Prefix:cache_prefix a world item (block_key_address bs) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ refine(cache_owned_return a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len R;specialize(Apart p len R);unfold segment_apart in *;lia. }
destruct Bank as(ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _).
assert(Chain:current_chain pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Inv) & _).
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Floor Own)
ev rec tail Chain ev rec (or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Ia:xinv ev rec tail l a)by(change(xinv ev rec tail l (state_frame a));now rewrite Same).
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Same).
assert(Aa:guest_arenas a)by(change(guest_arenas(state_frame a));now rewrite Same).
assert(Ga:packet_cache_gap msg a ((ev,rec)::tail)).
{ change(packet_cache_gap msg (state_frame a) ((ev,rec)::tail));rewrite Same;exact(Gap ev rec tail Chain). }
destruct(receipt_log_cache start a b root stack ev rec tail l (w2n op) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first world item (block_key_address bs)
M Site Range Fetch Nest Ia Ba Aa Copy (reserved_log_transfer pre a bs tx msg fence first ev Same Res) Ga Small Loc Prefix Placed Call)as(Pl & Li).
split.
- exists world,item;exact(conj Loc(conj Pl(conj Li(conj Journal(Move _ Group))))).
- exists world,item,more,bytes;exact(conj Region(conj MsgGap(conj Packet(conj Size(conj Work(conj Pl(conj Li(conj Away(conj Clear(Move _ Tables)))))))))).
Qed.
End Qc1u.

Module Qc1v.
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
Import Qaw QY QT QQQ QU QZ QaE Qfx QQ Qab QJ Qac Q1D Qia Qhr QkB QaCr QaH QaQ QN Qam Qar QaJ Qad Qbe QaS Qae.
Import Qaz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

 
Definition ordinary_journal_word {F}(s:state 64 F)bs tx (log:word 64) msg fence first addr:=
exists owns b len,runtime_tables_owning s bs tx msg fence first owns /\
owns b len /\((w2n addr+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n addr) /\
~(w2n log<=w2n addr<w2n log+journal_bytes)) /\contained_word b len addr.

Lemma ordinary_packet_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp stop log ->
ordinary_journal_word s bs tx log msg fence first addr ->
ordinary_journal_word t bs tx log msg fence first addr /\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W (owns & b & len & Rt & O & L & Cell).
pose proof(combine_runtime_regions s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists (fun p k=>owns p k \/message_table_regions bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+ exact(reserved_tables_across_journal s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After
(or_intror Reg) Bs Ts Dom Byte (fun a K A=>W a (or_introl K) A)).
+ exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & Gap & Fm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold contained_word in Cell;apply W;[left;lia|].
exact(proj2 L).
Qed.

Lemma ordinary_packet_table_update {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:
ordinary_journal_word s bs tx log msg fence first addr ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
memory t addr=memory s addr.
Proof.
intros(owns & base & len & R & Own & Above & Cell) Member Field M T Body.
pose proof R as(hp & old & fresh & warm & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _ & Bounds).
destruct(row_binding_member s tx tx_rows fresh spec Tx Member)as(pre & row & post & Rows & Binding).
pose proof Binding as((_ & Actual) & _ & _).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready & Apart).
destruct(Bounds _ _ Own)as(Lo & Size & End).
destruct Body as[(key & value & K & V & Run)|Run].
- exact(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End
(proj1(apart_as_segments _ _)Apart _ _ Own)Cell).
- apply(runtime_delete_writes s t row hp ret Ready(proj1 M)T Run).
intros(x & k & Seg & C);pose proof(Apart _ _ x k Own Seg);unfold contained_word,segment_apart in *;lia.
Qed.

Lemma ordinary_packet_jset {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
ordinary_journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(returning_jset_writer_frame root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia) J Cap Tab Key Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & Te & Ke & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:heap_ptr_at en stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp stop addr
Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity) Domain Byte Frame Item)as(Next & Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
assert(Slot:gas_cell en tx(record_offset spec)=Word tab).
{ rewrite <-Field;unfold gas_cell;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(memory(state_frame t)addr=memory s addr);rewrite End.
exact(eq_trans (ordinary_packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member Slot (path_mapped _ _ _ _ Map At) Te (or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval)))))) Keep).
Qed.

Lemma ordinary_packet_jdel {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
ordinary_journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(runtime_jdel_prepares_table_delete_frame root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(en & last & v & Seen & Eval & End & Live & Table & Key & Old & _ & hp & top & Ptr & Stop & Al & Span & Bs & Ts & Dom & Byte & Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(state_frame t)addr=memory s addr);rewrite End.
destruct(ordinary_packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp top addr
Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next & Keep).
exact(eq_trans (ordinary_packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member (eq_trans(Old _ (transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen) Table (or_intror Eval)) Keep).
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
Import Qaw Qfy QbP Qbl QaA Qc1 Qa1N QaKD Qdy QT QQQ Qod Qavw QcS Qsj QB2 QnR QsY Qvv Qaq Qlu QkO QaE Qa4 QQ Qa6 QeT Qat QpR QeM Qyp Qhk Qan QJ Qac Qaro QaH QaQ QN Qam QqF Qa7 Qaz Qbv QaJ Qad Qau Q7b Qae.
Import Quj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Local Example journal_parameters:
sget(Qhk.params(strlit "jset"))(strlit "key")=Some One /\
sget(Qhk.params(strlit "jset"))(strlit "value")=Some One /\
sget(Qhk.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma ordinary_packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:
state_frame y=state_frame x ->ordinary_journal_word x bs tx log msg fence first addr ->ordinary_journal_word y bs tx log msg fence first addr.
Proof.
intros Eq (owns & b & n & R & Rest).
exists owns,b,n;exact(conj(preserve_reservations_frame x y bs tx msg fence first Eq owns R)Rest).
Qed.

Theorem ordinary_owner_jcall_packet {F}(u t:state 64 F) g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:
owner_jcall u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
ordinary_journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M & Ru & _ & J & Cap & Ts & row & rest & Row & ->) Before After Hg En Run Item.
destruct(jrow_entry u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab & T & Slot).
pose proof(QqF.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
set(s:=set_locals ls(dec_clock u))in *.
assert(Ms:mapped s)by(destruct M as(C & D);split;[exact C|exact D]).
pose proof(rt_same u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk & Sv & Dk).
destruct Hg as[->| ->].
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En QB2.jset_lookup)as ->.
destruct(So _ _ Sk)as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] & V & Shv);try discriminate Shv.
exact(ordinary_packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr
Ms Rs Before After J Cap Row Slot T K V (reached_root _ s) Run (ordinary_packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En QB2.jdel_lookup)as ->.
destruct(So _ _ Dk)as([[key]| |] & K & Sh);try discriminate Sh.
exact(ordinary_packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr
Ms Rs Before After J Cap Row Slot T K (reached_root _ s) Run (ordinary_packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem ordinary_transient_journal_packet {F}(e u:state 64 F) q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(function_body guestFn_set_transient_storage)e q u ->calls_here q g args ->g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->
ordinary_journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(set_transient_jcall e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:evm_quiet_fn g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return u t g args b ls rt r (proj1(proj1 Owner)) Quiet Enter Run Flow)
as(ret & ->).
exact(ordinary_owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr
Owner Before After Kind Enter Run Item).
Qed.
Definition ordinary_journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=
forall u t g args ret,
lreach transient_body e (panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
ordinary_journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.

Lemma ordinary_transient_packet_tail {F}(e:state 64 F) bs pl rows n bo arr tx log builder msg fence first addr:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->ordinary_journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
exact(ordinary_transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr
M R Before After J Cap Sk Order So L (conj eq_refl eq_refl) Kind En Body Logic.I Item).
Qed.

Theorem ordinary_transient_packet_word {F}(e t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret a:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
ordinary_journal_word e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(ordinary_transient_packet_tail e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
destruct Item as(owns & base & len & Rt & O & High & Cell).
pose proof Rt as(hh & _ & _ & _ & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(E:hh=h)by(unfold heap_ptr_at in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold contained_word in Cell;lia. }
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(QkO.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(proj1 High)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & Be2 & _).
pose proof(combine_runtime_regions e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/message_table_regions bs pl rows n bo arr tx log builder fence first p k).
assert(R2:runtime_tables_owning x2 bs tx msg fence first wide).
{ refine(owning_storage_key_frame e x2 bs tx msg fence first wide Both _ (proj1 Order)(proj2 Order) _ _ _ _).
- right;left;apply Qfy.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:ordinary_journal_word x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite <-Same.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(store_eval_frame _ _ _ _ E5)as(_ & G5 & _ & Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[lia|].
change(w2n h+8*4<dimword 64);rewrite limit_val in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4' & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:runtime_tables_owning x5 bs tx msg fence first wide).
{ refine(reserved_tables_across_older_frame x2 x5 bs tx msg fence first h (heap_next h (n2w 32)) wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold heap_ptr_at;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:ordinary_journal_word x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl) Rest Item5)(Keep a (Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem ordinary_tstore_site_packet {F}(h y t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->finish_or_error r ->
ordinary_journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(tstore_transient_entry h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(QqF.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
exact(ordinary_transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr
Mc (rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq) Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk) Order So Run (ordinary_packet_word_frame y (set_locals ls(dec_clock y)) bs tx log msg fence first addr eq_refl Item)).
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
Import Qaw QamK QT QuM Qvv QZ Qaq Qjq QQ QlH Qan QJ Qaro QkA QN Qa7 Qad.
Import Quj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Theorem ordinary_tstore_packet_entry {F}(h y:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
w2n kb+32<=w2n bs ->ordinary_journal_word h bs tx log msg fence first addr ->
ordinary_journal_word y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit (owns & base & len & R & Item & Floor & Cell).
pose proof(proj1 M)as C;pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->tstore_side ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S & _) Q;subst a;rewrite frame_slot_offset in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[function_body guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[calls_here]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x1 & E1 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1 & G1 & D1 & B1 & C1 & _).
assert(C1':code x1=guest_table)by(rewrite C1;exact C).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Run2 & _ & _ & L)];[nc E0 Hc|].
destruct(pop_call x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2 & D2 & B2 & C2 & M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=guest_table)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & _ & _ & L)];[nc E0 Hc|].
destruct(pop_call x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3 & D3 & B3 & C3 & M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=guest_table)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x4 & E4 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(charge_call x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4 & D4 & B4 & C4 & L4 & M4).
assert(Cx4:code x4=guest_table)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v5 & Ev5 & _ & L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(u256_call x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6 & D6 & B6 & C6 & L6 & M6).
assert(Cx6:code x6=guest_table)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v7 & _ & _ & L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x8 & _ & L)]];[nc E0 Hc| |exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
refine(arith_runtime2 h x7 bs tx msg fence first owns _ (w2n bs) R Tables Prefix (N.le_refl _) _ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top & _ & _ & _ & H & _ & Cap & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:tstore_side ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite (M6 a (proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a (Off 64 a ltac:(lia) Side)(Off 184 a ltac:(lia) Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia) Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia) Side)).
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
Import QdZ Qbl QlA QJb QaO3 Qan3 QaEp QaRB QT QBA QfD QhB Qh3 Qdm Qiy QBz Qvv QAu QaT Qaq QKU Qcq Qak Qtm QSC QaE Qa4 Qlo Qlr QQ Qa6 QcQ QPs QbO Qpg Qab QJ Qg2 Qag Qaro QcE9 Q7Y QadO QcFa QcFb QlY Qhf QaH QN Qam Qa7 QG Qqd Qaz Qbv Qae.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Theorem ordinary_transient_packet_body {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
scratchStart<=w2n rec ->executing_stack_state h ev rec ->
evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
w2n kb+32<=w2n bs ->
w2n kb+32<=w2n addr ->kept_class ev rec addr ->cellP h ev rec addr(memory h addr) ->
ordinary_journal_word h bs tx log msg fence first addr ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Past Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & Top & FitM & _).
assert(Bounds:w2n kb+32<=w2n addr /\w2n addr+8<=scratchStart).
{ destruct Mode as(owns & base & len & (top & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O & High & Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold contained_word in Cell;lia. }
destruct Bounds as(AfterMsg & LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At Current En Body Flow.
exact(packet_stack_writer _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(executing_stack_high_keys x z ev rec Fr Gap ltac:(intros;now rewrite G) High (proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(Words addr (or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a (N.le_trans _ _ _ Lo Addr)). }
pose proof(executing_stack_high_keys x z ev rec Fr Gap
(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body) High (proj1 Current))as Stack.
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(ordinary_tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow
(ordinary_tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.
End Qc1v.

Module Qc1w.
Import Qc1s BBCopy Qcq Qh4 Qa6.
Import QaK.
Import Qit.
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
Import QiY QaVA QaBD Qh3 Qdm Qap QaT Qaq Q33 QKU Qak Qi5 Qlo QNH QQ QcP QbO Qab Qaf7 Qagr QawH Qai QJ Qag QaHy Q7Y QadO Qaa QaQ QN Qam QpO QaFY QG Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaZy Qbfw QT5 QrJ Qaw Qbn Qas Qdw Qdp QdJ Qawo QtJ Qlp Qxl Qaz Qim Qct Qa4 Qd5 Qac Qdm.

Import QbJG QaWS Qb62 Q38 Qqk.

Import Qgu QcQ QcF4 QcF5 QLx QEg.


Import Qpu Qc1t Qr1.


Import Qc1v QbJA QbNx QbBo Qc9 Qah QBz QAu Qtm QSC QBA Qc1 QaRB QaH Qam QaE Qhq Qik Qvv Qlr Qqd QnX.
Import Parameters.

Theorem ordinary_tstore_dispatch input ctxt s0 k lower (pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call a ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->creation_journal_names a log ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
state_frame a=state_frame pre ->caller_table_links pre ->banked_buffer_head start pre ->
eval a frame_opcode_fetch=Some(ValWord(n2w 93)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start M0 Site Bounds KeyGap Names Base Room Equal Links (ev & rec & tail & root & stack & X & Nest & _) Fetch Call Cut G Ga.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Floor.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(initialized_dispatch_key_bounds input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hi).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k a _ _ D Site (reached_root _ _))as(bs0 & B & K0).
rewrite Bs in B;injection B as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In 93 simple_ops)by(cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec 93 _ _ (simple_route 93 Simple)(simple_fn 93 Simple) Fetch M Fr Gap Floor _ Call Cut Ga).
intros h y r At Frame Body Good Tick (Reg & Cold & Cache).
change(reached frame_dispatch_call a (function_body guestFn_op_tstore) h)in At.
change(evaluate(function_body guestFn_op_tstore,h)=(r,y))in Body.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Hit.
pose proof(eq_trans Frame Equal)as E.
pose proof(caller_table_links_frame pre h E Links)as L.
pose proof(executing_stack_data pre h ev rec (f_equal (@memory_globals _) E) X)as St.
assert(Gl:globals h=globals a)by exact(f_equal (@globals _ _) Frame).
assert(J:creation_journal_names h log)by(unfold creation_journal_names;rewrite Gl;exact Names).
rewrite <-Gl in Key,K0.
assert(Keep:forall more,runtime_tables_owning h bs tx msg fence first more ->
registered_heap y bs pl rows n bo arr tx log buf ws dir floor msg fence first more packet(w2n stop-w2n packet) /\startup_stack y ev rec).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(join_reservations h bs tx msg fence first owns more (proj1 Reg) T)as All.
destruct(registered_tstore bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p l Q=>or_introl(Base p l Q)) Room Bounds start h y ev rec kb r M0 Hit Fr Gap Key Lo Hi KeyGap J K0 Order
(proj1 St)(conj(conj All(proj2 Reg)) L) Body Good)as(((Rw & Cat) & _) & End).
exact(conj(conj(runtime_subset y bs tx msg fence first more wide Rw(fun p l H=>or_intror H)) Cat) End). }
destruct(Keep owns (proj1 Reg))as(R & End);split;[exact End|split;[exact R|]].
assert(Msg:runtime_message_tables h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)
by(exact(runtime_subset h bs tx msg fence first _ owns (proj1 Reg) (fun p len A=>Base p len(or_introl A)))).
pose proof(key_apart_actual h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Msg Apart))as Ready.
pose proof Bounds as(BL & LB & BA & AT & _).
pose proof(proj1 Order)as BK.
change(w2n hp<=scratchStart)in Top.
assert(W:forall addr,w2n kb+32<=w2n addr ->ordinary_journal_word h bs tx log msg fence first addr ->memory y addr=memory h addr).
{ intros addr Past Mode.
assert(Small:w2n addr+8<=scratchStart).
{ destruct Mode as(more & p & len & (top & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound) & O & _ & Cell).
pose proof(proj2(proj2(Bound p len O)))as Limit;change(w2n top<=scratchStart)in Lim;unfold contained_word in Cell;lia. }
destruct(below_slot h ev rec addr Fr Gap St Small)as(Clear & _ & Live).
exact(proj2(proj2(ordinary_transient_packet_body h y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M0 Hit) Ready (proj1(proj1 St)) Fr Gap Key ltac:(lia) BL ltac:(lia)
(proj1 J)(proj2 J) K0 Order Floor St Body Good ltac:(lia) Past Clear Live Mode))). }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes start h y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_op_tstore,h) (proj1(path_mapped _ _ _ _ M0 Hit)) eq_refl _ _ Body)
(fun more T=>proj1(proj1(Keep more T))) _ _ Cold Cache).
- intros more T p len addr O High Cell;pose proof(proj1 Cell).
apply W;[lia|exists more,p,len;split;[exact T|split;[exact O|split;[split;[right;lia|lia]|exact Cell]]]].
- intros world Name _ addr From To.
rewrite Gl in Name,Key.
pose proof(proj2(dispatch_witness_workspace input ctxt s0 k a world kb D Site Name Key)).
apply W;[lia|exists owns,(n2w 88),(w2n bs+80-88);split;[exact(proj1 Reg)|split]].
+ apply Base;left;left;left;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qc1w.

Module Qc1x.
Import QaK.
Import Qit.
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
Import QiY QaVA QaBD Qh3 Qdm Qap QaT Qaq Q33 QKU Qak Qi5 Qlo QNH QQ QcP QbO Qab Qaf7 Qagr QawH Qai QJ Qag QaHy Q7Y QadO Qaa QaQ QN Qam QpO QaFY QG Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaZy Qbfw QT5 QrJ Qaw Qbn Qas Qdw Qdp QdJ Qawo QtJ Qlp Qxl Qaz Qim Qct Qa4 Qd5 Qac Qdm.

Import QbJG QaWS Qb62 QnX Q38 Qqk.

Import Qgu QcQ QcF4 QcF5 QLx QEg.

Theorem ordinary_self_dispatch input ctxt s0 k lower (pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
under_output start frame_dispatch_call a ->mapped a ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n bo ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
banked_buffer_head start pre ->state_frame a=state_frame pre ->
caller_table_links pre ->(forall ev,active_child pre ev ->readable_target bs tx msg fence first pre ev) ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start U P (out & Init & Reach) M Nib Sponge Pl Bounds Key Base Room
(ev & rec & tail & root & stack & X & Nest & _) Equal Links Target Fetch Call Time G Ga.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec 71 _ _ (simple_route 71 (or_introl eq_refl))(simple_fn 71 (or_introl eq_refl)) Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
assert(St:executing_stack_state h ev rec)by(change(executing_stack_state(state_frame h)ev rec);now rewrite E).
pose proof(caller_table_links_frame pre h E Links)as L.
pose proof Bounds as(_ & _ & BA & End & _).
assert(K:w2n(block_key_address bs)+59<=w2n tx)by lia.
pose proof(receipt_lookup_indexes h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(runtime_subset h bs tx msg fence first _ owns (proj1(proj1 Gh))(fun p len R=>Base p len(or_introl R))) L K)as Ix.
destruct(ordinary_selfbalance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Base Room
input ctxt s0 k lower h y ev rec r D U P
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At))) Nib Sponge Pl Bounds K St Fr Gap Ix
(readable_target_frame bs tx msg fence first pre h ev E (Target ev(proj1(proj1 X))))
(conj L Gh) Body Good Low)as(Stack & _ & Post).
exact(conj (proj1 Stack) Post).
Qed.
End Qc1x.

Module Qa7p.
Import QbJE QbJF Qazm Qik.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QQQ Qd5 Qav Qbn Qap Qak QQ Qai QcT QJ QHy Qa7m Qa0Y QrJ QN QG Qaz QdJ.
Import QRP QabQ Q35 QaHd QaLF Qdw QaQ Qam QU Qc1 Qhq.
Import QT Qdp.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import QbBo Qa2g QnX Qaam Qik Qc9 Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Theorem ordinary_code_from_inputs input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->protected b size) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->

under_output start (function_body guestFn_create_finish) en ->
reached QG.entry_call start (function_body guestFn_create_finish) en ->w2n msg+176<=w2n packet ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop protected en.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut Links Live.
destruct Live as(Reg & Cold & Cache).
assert(J:journal_code(function_body guestFn_create_finish))by(split;reflexivity).
pose proof(payment_code_publications input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut (conj Reg Links))as(New & _).
split;[exact New|].
destruct(history_publication_heap input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut Reg Links)as(Frame & Upper).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Mx.
refine(cache_after_reserved_writes start x y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)
Frame Upper _ Cold Cache).
intros world _ (Front & _ & _ & nib & K & Bound) a Lo Hi.
assert(Order:input_nibble_order start a).
{ intros q Q;rewrite K in Q;injection Q as <-;lia. }
destruct Target as(key & region & Address & Tgt & Size & Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(combine_runtime_regions x bs tx msg fence first protected region (proj1 Reg) Tgt)as Tables.
assert(Query:owned_query 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b l ->wide b l)
by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide (n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:contained_word (n2w 88)(w2n bs+80-88) a).
{ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(history_hash_word _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) wide start a M (declaration_base _ _ _ D) Root Prefix
(Base _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
(ex_intro _ _ (ex_intro _ _ (conj Prefix Cell))) _
x y hp len rv At (ex_intro _ key(conj Address Query)) Code Len Small Range Exec Cut (conj(conj Tables (proj2 Reg))Links)).
refine(ordinary_code_updates_low _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a
(path_mapped _ _ _ _ M Root) Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(ordinary_accounts_low input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia) Order).
Qed.
End Qa7p.

Module Qc1y.
Import QnR.
Import QY Qc9 Qa0v QsA QjX.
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

Import Qlp.
Import Qaw Qfy Qbj Qh4 Qby Qas Qdq Qah QbMe Qd5 Qde QaT Qbb Qasv QSC Qdh QQ Qab Qer QJ Qq7 Qdw Qads Qnq QIl Qbh QaH QN Qam QG Qaz Qbv Qej Qad Qaay Qdp.
Open Scope N_scope.

Import QnX Qazm QpM Qbq1 Qr8 Qgu Qb1 Qai Qik Qaa Qac QaR QbF QaK Qap Qae QU Qan.
Local Opaque evaluate guest_table guestAst.

 
Lemma ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
(forall world hp,witness_cache_after_workspaces start world ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=QnX.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub (BLg & LBo & BoArr & TxEnd & Low) Live (Reg & Cold & Cache).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).

pose proof Cache as(world & item & owner & size & _ & _ & _ & _ & Work & Place & CLive & _).
pose proof CLive as(h & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
pose proof Place as(lo & hi & _ & tab & _ & _ & _ & _ & Eq & Limit0 & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
destruct(Frame world hp Work H Max)as(Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,s)(proj1 M)eq_refl _ _ Call)as Ws.
destruct(packet_interval start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet owns world H Stop Al
(conj(N.le_refl _)Max) Dom Byte (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto))
Ws Name (fun a Bound End=>W a ltac:(lia) End) G Cold Cache)as(GroupT & ColdT & CacheT).
split;[split;[exact GroupT|]|exact(conj ColdT CacheT)].
assert(RowWords:forall items,reusable_instance_group s hp owns items ->
forall a,lookup_layout_cell bs tx msg items a ->memory t a=memory s a).
{ intros items Group a [C|[C|[C|(r & b & len & R & Seg & C)]]];unfold contained_word in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg (Apart _ _ b len Prefix Seg)).

destruct Ready as(Base & _ & Str & Ready0).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
refine(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) hp hp old fresh warm
M Cat L _ Stop (N.le_refl _) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir ps rs zs floor Lists Floors b len Piece).
unfold contained_word in C;apply W;lia.
+ intros ix IxName Ready Start b len Seg a C.
pose proof(instance_span s hp ix b len Ready Seg).
unfold contained_word in C;apply W;lia.
Qed.


Lemma ordinary_memory_dispatch input ctxt s0 k head pre s t lower v bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->reached driver head frame_dispatch_call s ->
Qb1.driver_prefix head pre ->lower+1<=clock pre ->state_frame s=state_frame pre ->
banked_buffer_head start pre ->driver_stack_placed s ->read_memory_code s v ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=QnX.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank Stack Kind Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop
D M (reached_trans _ _ _ _ _ _ Root At) _ Call Sub Bounds R).
intros world hp (Front & _) H Lim.
destruct(payment_memory_interval input ctxt s0 k head pre s t lower v hp D M U P Root At Prefix Cut Eq Bank H Lim Stack Kind Fetch Call)as(_ & Keys & W).
split;[exact Keys|intros;apply W;lia].
Qed.

Lemma ordinary_arithmetic_dispatch input ctxt s0 k s t op bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
driver_stack_placed s ->read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=QnX.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M Site Stack Ar Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop
D M Site _ Call Sub Bounds R).
intros world hp (_ & _ & (digits & Ptr & Bound) & _) H Lim.
assert(Dig:digit_workspace_before start world).
{ intros q Q;assert(q=digits) by exact(heap_fold _ digits q Ptr Q);subst q;exact Bound. }
destruct(arithmetic_interval input ctxt s0 k s t op world D M Site Ar Fetch Call Dig Stack)as(_ & Keys & _ & _ & W).
split;[exact Keys|intros;apply W;change(w2n hp<=scratchStart)in Lim;lia].
Qed.
End Qc1y.

Module Qc1z.
Import QhY.
Import Qby Qde.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QbL QaJ Qeh.

Import QaZw Qr1 QaIa Qads Qdw Qdp QdE Q5C.
Import Qa3o QaCF.
Import QuW Qayo Qas Qaw QnR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QHq Qcx QkF Qli QpM QmB QhU QI5 QW2 Qdo.
Import Parameters.


Import Qa3q Qarn Qc1 Qhq.
Import Qa5v.

Import QMt QaSE Qce7 Qd5 QaT QnX Qik Qah Qan Qer Qbj QG.
Local Opaque evaluate guest_table.
Lemma ordinary_blockhash start (s t:S) bs pl rows n bo arr tx log buf cell dir floor msg fence first (other:word 64->N->Prop) packet stop:
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
driver_stack_placed s ->eval s frame_opcode_fetch=Some(ValWord(n2w 64)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=QnX.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
Live s ->Live t.
Proof.
intros M0 Site (ev & rec & Fr & Small & Space & Stack) Fetch Call Sub Geo Live ((More & Cat) &
(world & item & Gaps & Place & Cache & Journal & Group) &
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(ancestor_sparse_dispatch start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Small Space Stack Bs ltac:(lia) Call)
as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->runtime_tables_owning s bs tx msg fence first X ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)).
{ intros X Covered R.
exact(payment_ancestor_registered s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)
M (conj R Cat) (fun b len B=>Covered _ _ (Sub b len B)) Geo Keys Dom Byte W). }
split;[exact(Transfer other (fun _ _ O=>O) More)|].
assert(Frame:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X).
{ intros X RT.
pose proof(join_reservations s bs tx msg fence first other X More RT)as Both.
exact(runtime_table_restriction t bs tx msg fence first _ X (fun _ _ O=>or_intror O)
(proj1(Transfer _ (fun _ _ O=>or_introl O) Both))). }
pose proof Cache as(h & Ptr & _ & _ & Low & Old).
pose proof(heap_fold s hp h H Ptr)as ->.
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
pose proof Old as(_ & (_ & Slot) & _ & Fit & Ready).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:cache_placed t world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Fit).
intros;apply W;unfold outside_ancestor;lia. }
assert(New:live_cache t world item).
{ assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low
(cache_regions_frame s t hp hp world item Old (N.le_refl _) Ws Dom Byte _))))).
intros b len a Reg C;unfold contained_word in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold outside_ancestor;lia.
- pose proof(instance_span s hp item b len Ready Seg).
pose proof(Gap b len Seg);destruct Geo as(Bl & Lb & Ba & _).
apply W;unfold outside_ancestor;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qc1z.

Module Qc1A.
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

Import Qlp.
Import Qaw Qfy Qbj Qh4 Qby Qas Qdq Qah QbMe Qd5 Qde QaT Qbb Qasv QSC Qdh QQ Qab Qer QJ Qq7 Qdw Qads Qnq QIl Qbh QaH QN Qam QG Qaz Qbv Qej Qad Qaay Qdp.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Import QhY.
Import Qby Qde.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QbL QaJ Qeh.

Import QaZw Qr1 QaIa Qads Qdw Qdp QdE Q5C.
Import Qa3o QaCF.
Import QuW Qayo Qas Qaw QnR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QHq Qcx QkF Qli QpM QmB QhU QI5 QW2 Qdo.
Import Parameters.


Import Qa3q Qarn Qc1 Qhq.
Import Qa5v.

Import QMt QaSE Qce7 Qd5 QaT QnX Qik Qah Qan Qer Qbj QG.
Local Opaque evaluate guest_table.

Import QbNx.
Theorem ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
(forall hp,heap_ptr_at s hp ->w2n hp<=scratchStart ->driver_stack_placed s ->driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->
w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
driver_stack_placed s ->registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros D start M0 Site Frame Call Sub End (_ & _ & _ & TxEnd & Low) Reg Stack.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(block_key_address bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
assert(RowWords:forall items,reusable_instance_group s hp owns items ->
forall a,lookup_layout_cell bs tx msg items a ->memory t a=memory s a).
{ intros items Group a [C|[C|[C|(r & b & len & R & Seg & C)]]];unfold contained_word in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg (Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold segment_apart in Far.
destruct Ready as(Base & _ & Str & Ready0).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(runtime_group_snapshot s bs tx msg fence first hp owns G H)as(os & fs & ws & _ & _ & _ & Group & Recover).
exact(Recover t hp Stop Al (conj(N.le_refl _)Max) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte (RowWords _ Group)).
- refine(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop (N.le_refl _) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir ps rs zs floor Lists Floors b len Piece).
unfold contained_word in C;apply W;lia.
+ intros ix Name Ready Start b len Seg a C.
pose proof(instance_span s hp ix b len Ready Seg).
unfold contained_word in C;apply W;lia.
Qed.

Lemma ordinary_tload input ctxt s0 k (s t:S) bs pl rows n bo arr tx log buf cell dir floor msg fence first (other:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
driver_stack_placed s ->eval s frame_opcode_fetch=Some(ValWord(n2w 92)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->
w2n(block_key_address bs)+64<=w2n bo ->creation_journal_bounds bs tx log bo arr floor ->
let Live:=QnX.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
Live s ->Live t.
Proof.
intros D start M0 Site (ev & rec & Fr & Small & Space & Stack) Fetch Call Sub KeyBo Geo Live ((More & Cat) &
(world & item & Gaps & Place & Cache & Journal & Group) &
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(w2n hp<=scratchStart)in Max.

pose proof Geo as(Bl & Lb & Ba & TxEnd & Floor).
assert(Lower:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;change(w2n bs<=scratchStart);lia).
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs)D Site Fetch Fr Small Space Stack Key Sk ltac:(lia) ltac:(lia) Call)as(St1 & Keys & W).


pose proof Cache as(_ & _ & _ & _ & _ & World & _).
pose proof(proj2(dispatch_witness_workspace input ctxt s0 k s world kb D Site World Key))as BeforeWorld.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->runtime_tables_owning s bs tx msg fence first X ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)).
{ intros X Covered R.

refine(ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)
D M0 Site _ Call (fun b len B=>Covered _ _ (Sub b len B)) ltac:(lia) Geo (conj R Cat)
(ex_intro _ ev (ex_intro _ rec (conj Fr(conj Small(conj Space Stack)))))).
intros top Top Bound _;split;[exists ev,rec;exact(conj Fr(conj Small(conj Space St1)))|split;[exact Keys|]].
intros a X0 Y Z;apply W;[unfold tload_keep;lia|lia]. }
split;[exact(Transfer other (fun _ _ O=>O) More)|].
assert(Frame:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X).
{ intros X RT.
pose proof(join_reservations s bs tx msg fence first other X More RT)as Both.
exact(runtime_table_restriction t bs tx msg fence first _ X (fun _ _ O=>or_intror O)
(proj1(Transfer _ (fun _ _ O=>or_introl O) Both))). }
pose proof Cache as(h & Ptr & _ & _ & Low & Old).
pose proof(heap_fold s hp h H Ptr)as ->.
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
pose proof Old as(_ & (_ & Slot) & _ & Fit & Ready).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:cache_placed t world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Fit).
intros;apply W;unfold tload_keep;lia. }
assert(New:live_cache t world item).
{ assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low
(cache_regions_frame s t hp hp world item Old (N.le_refl _) Ws Dom Byte _))))).
intros b len a Reg C;unfold contained_word in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold tload_keep;lia.
- pose proof(instance_span s hp item b len Ready Seg).
pose proof(Gap b len Seg).
apply W;unfold tload_keep;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qc1A.

Module Qc1B.
Import QcFV QAH.
Import Qb60 QbTl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QapP QFo Q1g QT QU QeN Qfm Qbf QbF QcY Qeq Qb1 QbA QQ QaR QdF Qab QaN QaB Qble QJ Qac QN QaF.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qgu QmD QtJ QbN5 QbAB QeN QjH QgU QnG Q1y QG Qaa.
Import SourceSemantics Parameters.


Import QFD Qqb QcX Qdm QnS Qer Qct QaK QC0 Qai QcfT.


Import QcqF QaQ5 QY Qa4.
Lemma timed_ordinary_finish_stack input ctxt s0 k cut head(mid ep b en z:state 64 HostMemory.HostMemory) r L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from QG.entry_call start(cut+1) ->saved_pair_words QG.entry_call start(cut+1) ->
clean_residuals start cut ->mapped head ->reached QG.entry_call start driver head ->
reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->cut+1<=clock b ->
payment_origin L head mid cut ->
(forall u,live_history L head u ->enters_loop frame_guard u=true ->cut+1<=clock u ->banked_buffer_head start u) ->
evaluate(QgU.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)QcX.finish_body en ->
evaluate(QcX.finish_body,en)=(r,z) ->
reached frame_finish_select mid child_arm ep ->reached child_arm ep QcX.finish_body en ->cut+1<=clock z ->
driver_stack_placed z /\exists child rec parent prev,ordinary_parent_layout en child rec parent prev.

Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body Path Visit End.
exact(timed_history_finish_stack input ctxt s0 k cut head mid ep b en z r L D Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body).
Qed.
End Qc1B.

Module Qc1C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QapP QFo Q1g QT QU QeN Qfm Qbf QbF QcY Qeq Qb1 QbA QQ QaR QdF Qab QaN QaB Qble QJ Qac QN QaF.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qgu Qkd Qdm QgD QjJ QmD Qcj QjH QgU QeN Qag QbAB.


Import QhW QaDm.
Lemma returning_child_clock {F}(head mid ep b last:state 64 F) rv:
mapped head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head frame_finish_select mid ->evaluate(frame_finish_select,mid)=(None,b) ->
evaluate(QgU.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
clock last+1<=clock b.
Proof.
intros M Driver Hit Run Epi Arm.
destruct(reached_finish_selection head mid (proj1 M) Hit)as(x & Past & On & Sel).
set(z:=leave_local (dec_clock x)b(strlit "done")).
assert(Step:evaluate(frame_iteration,dec_clock x)=(None,z)).
{ unfold z.
change frame_iteration with (Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite (evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(frame_step_select,?st)]=>change(evaluate(frame_step_select,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite (proj2 (bool_decide_spec _) eq_refl);reflexivity.
}
pose proof(keeps_local_sound(strlit "go") (frame_step_select,before_selection(dec_clock x)) ltac:(vm_compute;reflexivity) _ _ Sel (or_introl eq_refl))as K1.
pose proof(keeps_local_sound(strlit "go") (QgU.epilogue_call,mid) ltac:(vm_compute;reflexivity) _ _ Epi (or_introl eq_refl))as K2.
pose proof(keeps_local_sound(strlit "go") (child_arm,ep) ltac:(vm_compute;reflexivity) _ _ Arm (or_introl eq_refl))as K3.

assert(G:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold z,leave_local;cbn [set_locals locals];rewrite res_var_lookup;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(set_var_key(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go") ltac:(discriminate)). }
assert(Guard:eval z frame_guard=eval x frame_guard)by(unfold frame_guard;cbn[eval];now rewrite G).

destruct(frame_loop_enter _ On)as(w & Test & NZ & Cl).
assert(Path:reached driver head frame_loop z).
{ eapply reached_child;[exact(buffer_prefix_reached head x Past)|apply(while_next_run _ _ _ w None z Test NZ Cl Step (or_introl eq_refl))]. }
rewrite Test in Guard.
assert(Pos:clock z<>0).
{ intro Zero.
assert(Timeout:evaluate(frame_loop,z)=(Some panSem.TimeOut,empty_locals z)).
{ unfold frame_loop;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
cbn[negb];rewrite Zero;reflexivity. }
pose proof(reached_timeout_propagates _ _ _ _ Path _ Timeout)as No;rewrite Driver in No;discriminate. }
pose proof(reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ w Guard NZ Pos))as Next.
pose proof(inner_exit_after_outer _ _ _ _ Next)as Bound.
destruct(evaluate(frame_iteration,dec_clock z))as[r t]eqn:It;rewrite Driver in Bound;cbn[snd]in Bound.
pose proof(evaluate_clock _ _ _ _ It)as Time;change(clock t<=clock z-1)in Time.
change(clock last+1<=clock z);lia.
Qed.
End Qc1C.

Module QcF6.
Import Qas3 Qd5 Qas Qaw Qbn.
Import QcF2 Qb60 QC0.
Import Qan.
Import QU QN.
Import QaT Qbf QJ Qab.
Import Qff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qit Qah Q5Y Qur QbM QaK QQ QaR QaN Qer Qac QtJ Qwm Qlp Q5X Qdw Qhg QBT QN QaF Qad Qbk Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QavP Qb1 QdF QbA QbF Qmq QcY QiR QaB Qct Qaa Qaf Qac Qae Qaq QaF QaN.
Import QmD.
Import HostMemory.
Import Q38 QpM QnX Qik QF0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaDl.
Import QgU QaIK Q4g Qpj QjH QDw Qarp Qcz Qqt.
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
Import Qit QjH QT QuZ Qee QvO QcX Qa4 QQ Qab QaB Qer QJ Qac QtJ Qbfi Qlp Qdw Qhg QN QBs Qau Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaU0.
Import QaWS QcX Qaq QaK QbS.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Lemma ordinary_cached_catch (s t:S):
mapped s ->evaluate(child_catch,s)=(None,t) ->G s ->driver_stack_placed s ->G t.
Proof.
intros Ms Run Gs (ev & rec & Fr & Low & Gap & Ez & Cz & Bz & Sz).
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Me:mapped en)by exact Ms.
destruct(move s en eq_refl Gs)as(Re & Cold & Cache).
apply(move u (set_locals(locals s)u) eq_refl).
destruct(exception_catalog_footprint en u ev rec err rv Me Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en u hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+ refine(registered_table_heap_frame en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(packet_cache_open start en u hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (exception_fn,en) (proj1 Me) eq_refl _ _ Body) Cold Cache).
Qed.

Definition ordinary_finish_body (ep:S):=
forall en r z,reached child_arm ep finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) finish_body en ->state_frame en=state_frame ep ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->G z /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed z).

Definition ordinary_finish_sites (ep:S):=
forall en r z,reached child_arm ep finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) finish_body en ->state_frame en=state_frame ep ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
((exists kid rec parent prev,ordinary_parent_layout en kid rec parent prev /\
ordinary_row_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) \/
( empty_word en /\
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) /\
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en)) /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed z).

Lemma ordinary_body_from_sites (ep:S):
(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped ep ->ordinary_finish_sites ep ->ordinary_finish_body ep.
Proof.
intros Base Bounds M Sites en r z Hit Edge Eq Run Flow Cut Ge.
destruct(Sites en r z Hit Edge Eq Run Flow Cut Ge)as(Site & Raised).
split;[|exact Raised].
pose proof(path_mapped _ _ _ _ M Hit)as Men.
assert(Ready:empty_word en /\
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) /\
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
Owned Room en Men Empty Frames Calls) Run Flow Cut Ge).
Qed.
Lemma ordinary_child_arm ep t:
mapped ep ->evaluate(child_arm,ep)=(None,t) ->lower<=clock t ->
G ep ->ordinary_finish_body ep ->G t.
Proof.
intros M Arm Cut Gp Body.
destruct(step_decl_path _ _ _ _ _ _ _ _ (reached_root child_arm ep) Arm)as(v & u & [= <-] & Invoke & Run & ->).
destruct(normal_finish_invocation_timed _ _ _ _ (proj1 (path_mapped _ _ _ _ M Invoke)) Invoke Run)as(en & Here & Edge & Entry & Out).
change(state_frame en=state_frame ep)in Entry.
assert(Ge:G en).
{ exact(move ep en Entry Gp). }
change(lower<=clock u)in Cut.
destruct Out as[(rv & z & Ret & Exit & Time)|(exn & z & Throw & (h & last & Caught & H & Err & Hand & End) & Time)].
- exact(move z (leave_local ep u(strlit "err2")) Exit (proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia) Ge))).
- apply(move last (leave_local ep u(strlit "err2")) End).
destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia) Ge)as(Gz & Stack).
exact(ordinary_cached_catch h last (path_mapped _ _ _ _ M Caught) Hand
(move z h H Gz) (registered_stack_frame z h H (Stack exn eq_refl))).
Qed.
End Driver.
End QcF6.

Module Qc1D.
Import QAH Qc1B.

Import Qb60 QbTl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QapP QFo Q1g QT QU QeN Qfm Qbf QbF QcY Qeq Qb1 QbA QQ QaR QdF Qab QaN QaB Qble QJ Qac QN QaF.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qgu QmD QtJ QbN5 QbAB QeN QjH QgU QnG Q1y QG Qaa.
Import SourceSemantics Parameters.


Import QFD Qqb QcX Qdm QnS Qer Qct QaK QC0 Qai QcfT.


Import QcqF QaQ5 QY Qa4.

Import Qc1C QcF6 QnX QhW.
Section Driver.
Variables (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G start:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma ordinary_returning_sites input ctxt s0 k cut head(mid ep b last:state 64 HostMemory.HostMemory) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from QG.entry_call start(cut+1) ->saved_pair_words QG.entry_call start(cut+1) ->
clean_residuals start cut ->mapped head ->reached QG.entry_call start driver head ->
evaluate(driver,head)=(Some(panSem.Return rv),last) ->cut<=clock last ->
reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->payment_origin (G start) head mid cut ->
(forall u,live_history (G start) head u ->enters_loop frame_guard u=true ->cut+1<=clock u ->banked_buffer_head start u) ->
evaluate(QgU.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
reached frame_finish_select mid child_arm ep ->
(forall en r z,reached child_arm ep QcX.finish_body en ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)QcX.finish_body en ->
state_frame en=state_frame ep ->evaluate(QcX.finish_body,en)=(r,z) ->
finish_or_error r ->cut+1<=clock z ->G start en ->driver_stack_placed z ->
forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->
ordinary_row_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) ->
ordinary_finish_sites start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep.
Proof.
intros D start Layout U P Clean M Root Driver Time Hit Done Run Origin Heads Epi Arm Path Rows en r z Visit Edge Frame Body Exit Low Live.
pose proof(returning_child_clock head mid ep b last rv M Driver Hit Run Epi Arm)as Extra.
pose proof(inner_exit_after_outer _ _ _ _ Visit)as End;rewrite Arm,Body in End;cbn[snd]in End.
destruct(timed_ordinary_finish_stack input ctxt s0 k cut head mid ep b en z r (G start) D Layout U P Clean M Root Hit Done Run
ltac:(lia) Origin Heads Epi Arm Edge Body Path Visit ltac:(lia))as(Stack & child & rec & parent & prev & Facts).
split;[left|intros;exact Stack].
exists child,rec,parent,prev;split;[exact Facts|exact(Rows en r z Visit Edge Frame Body Exit ltac:(lia) Live Stack child rec parent prev Facts)].
Qed.
End Driver.
End Qc1D.

Module Qa00.
Import QbZq QtK QCj Qr1 Qdv Qav Qeq QBa QaLA.
Import QcqL QJJ Q38.
Import Qvf.
Import QaZB Q6Z Qnh.
Import QaE8 Qdm QvH Qaq.
Import Qc1u Qm9 Qh4 Qae.
Import Qc1w.
Import Qb63.
Import Qc1x QiY.
Import Qa7p QrJ QdJ Qap.
Import Qaa.
Import Qc1y Qc1z Qc1A QsA QmQ Qr8 BBCopy QtI Qaz.
Import QaQ5.
Import Qc1D Qb60 Qhu Qai Qgu QbF QbA Qa4 QjH.
Import SourceSemantics.
Import Qas3 Qd5 Qas Qaw Qbn.
Import Qa7o QpP.
Import QcF6.
Import Qan.
Import QU QN.
Import QaT Qbf QJ Qab.
Import Qff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qit Qah Q5Y Qur QbM QaK QQ QaR QaN Qer Qac QtJ Qwm Qlp Q5X Qdw Qhg QBT QN QaF Qad Qbk Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QavP Qb1 QdF QbA QbF Qmq QcY QiR QaB Qct Qaa Qaf Qac Qae Qaq QaF QaN.
Import QmD.
Import HostMemory.
Import Q38 QpM QnX Qik QF0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaDl.
Import QgU QaIK Q4g Qpj QjH QDw Qarp Qcz Qqt.
Import Qaw Qit Qas QT Qd5 Qbn QKR QB3 Qre QQ Qab QeM Qan QJ Qii QaCc QaQ2 QaT8 QGF Q5B Qdw Qhg QN Qao QadY Qdp.
Open Scope N_scope.

Import alignment.
Import Qbb4 Q7Z QaKR QayP.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_inputs (s:S) :=
(forall u,live_history G s u ->enters_loop frame_guard u=true ->lower+1<=clock u ->banked_buffer_head start u) /\
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin G s a lower ->G a ->
(forall q args x ls rt v z,reached QgU.epilogue_call a q x ->
calls_here q(strlit "state_restore")args ->
QJ.entry_call x(strlit "state_restore")args (function_body guestFn_state_restore) ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(function_body guestFn_state_restore,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->state_frame call=state_frame a ->G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
((caller_table_links a /\history_read_limit a dir (w2n tx) /\
exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) \/
(caller_table_links call /\history_read_limit call dir (w2n tx) /\cache_journal_clear call bs arr tx log /\
exists address,floored_live call bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)))) /\
(forall ep,evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->
(forall en r z,reached child_arm ep QcX.finish_body en ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)QcX.finish_body en ->
state_frame en=state_frame ep ->evaluate(QcX.finish_body,en)=(r,z) ->
finish_or_error r ->lower+1<=clock z ->G en ->driver_stack_placed z ->
forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->
ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(fun _=>True) en))) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->driver_stack_placed a ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
payment_origin G s a lower ->G a ->
history_dispatch_edge G s a b lower ->
forall pre,Qb1.driver_prefix s pre ->live_history G s pre ->enters_loop frame_guard pre=true ->
lower+1+1<=clock pre ->state_frame a=state_frame pre ->
(List.In(w2n op)packet_writers ->
ordinary_storage_entry start s pre bs pl rows n bo arr tx log buf dir msg fence first owns G) /\
((w2n op=60 \/List.In(w2n op)log_bytes \/List.In(w2n op)packet_ranges) ->payment_meter pre)).

Lemma ordinary_cache_from_inputs (s:S) input ctxt s0 k last rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
under_output start driver s ->(forall p x,reached driver s p x ->creation_journal_names x log) ->
mapped start ->payment_seeds start lower ->reached QG.entry_call start driver s ->
evaluate(driver,s)=(Some(panSem.Return rv),last) ->lower<=clock last ->
mapped s ->(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
w2n(block_key_address bs)+64<=w2n log ->w2n(block_key_address bs)+64<=w2n bo ->creation_journal_bounds bs tx log bo arr floor ->ordinary_cache_inputs s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros Decl Eq U P Nib Sponge Pl Out Names M0 Seeds Root Driver TimeLast M Base KeyLog KeyBo Bounds (Heads & Branches & Other).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & (_ & _ & DestructReady & _ & _ & StoreReady & _) & Launch & Layout & Clean).
assert(U1:unpaired_releases_from QG.entry_call start (lower+1)).
{ intros p st f args body ls sh Full Hit Here Enter Tick;exact(U p st f args body ls sh Full Hit Here Enter ltac:(lia)). }
assert(P1:saved_pair_words QG.entry_call start (lower+1)).
{ intros tag st scratch frame Hit Tick;exact(P tag st scratch frame Hit ltac:(lia)). }
apply(ordinary_cache_split start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s M).
split.
2:{ intros a b op At Fetch No Body Cut Edge Origin Ga.
pose proof Origin as(pre & Past & On & Time & Same & Hist).
pose proof(banked_stack_frame start pre a (Heads pre Hist On Time)(eq_sym Same))as Stack.
assert(NP:~priced_stack_at a op)by(intro Test;exact(No(conj Test Stack))).
subst start.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(classic(read_arithmetic op))as[Ar|NotAr].
{ exact(ordinary_arithmetic_dispatch input ctxt s0 k a b op bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Ar Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(ordinary_blockhash _ a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
M0 Site Stack Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(ordinary_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Fetch Body (fun x len X=>Base x len(or_introl X)) KeyBo Bounds Ga). }
pose proof(pending_read_byte a op NotAr Hash Temp NP)as Cases.
pose proof(returning_dispatch_time _ s a b lower Edge)as High.
pose proof Edge as(q & pc & Prefix & History & OnQ & Iter & Again & Extra & SameQ & Pc & NC).
assert(EqQ:state_frame a=state_frame q)by(rewrite SameQ;reflexivity).
assert(HQ:lower+1+1<=clock q).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Bound;change(clock b<=clock q-1)in Bound;lia. }
assert(TimeQ:lower+1<=clock q)by lia.
destruct(Other a b op At Fetch NP Stack Body Cut Origin Ga Edge q Prefix History OnQ HQ EqQ)as(Entry & Meter).
pose proof(fun H=>payment_dispatch_ranges _ a q (proj1 M0) Site EqQ (Meter H))as Metered.
destruct(classic(List.In(w2n op)packet_writers))as[Writer|Reader].
{ pose proof(Entry Writer)as PreData.
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a q (eq_sym EqQ) Ga)as Pre.
pose proof PreData as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof(covered_incl q _ _ _ _ _ Incl Cover)as Covered.
pose proof(ordinary_account_entries _ s q bs pl rows n bo arr tx log buf dir msg fence first owns _
Prefix Pre Active Query (proj1(proj1 Pre)) Covered)as(Self & Balance).
assert(AtLog:ordinary_log_entry (set_clock k s0) q bs tx msg fence first dir).
{ pose proof Active as(_ & (Full & Pack & Owner & _) & _).
pose proof(consumer_arenas _ q frame_loop lower M0 (Qav.declaration_base guestAst _ s0 Decl) U P eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached s q Prefix)) ltac:(lia))as Arena.
refine(conj(proj1 Self)(conj Full(conj Pack(conj Owner(conj Arena(conj(covered_limit _ _ _ _ _ Covered) _)))))).
intros ev rec tail Chain.
exact(proj1(proj2(proj2(Storage ev rec tail Chain)))
(proj2(proj1(packet_owner_reserved _ q bs tx msg fence first Full Pack Owner)) ev rec tail Chain)). }
destruct(N.eq_dec(w2n op)71)as[IsSelf|OtherByte].
{ destruct(Self)as(Links & Target).
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsSelf in Fetch.
destruct Out as(out & Init & Head).
exact(ordinary_self_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room (Heads q History OnQ TimeQ) EqQ Links Target Fetch Body Cut Ga). }
destruct(classic(w2n op=60 \/(w2n op=49 \/w2n op=63 \/w2n op=59)))as[IsBalance|NotBalance].
{ destruct Out as(out & Init & Head).
exact(ordinary_balance_dispatch input ctxt s0 k lower q a b (w2n op) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room EqQ Balance (Heads q History OnQ TimeQ) (fun Eq=>proj1(Metered(or_introl Eq))) IsBalance Fetch Body Cut Ga). }
destruct(N.eq_dec(w2n op)93)as[TempStore|NotTempStore].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite TempStore in Fetch.
exact(ordinary_tstore_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl M0 Site Bounds KeyLog (Names _ _ At) Base Room EqQ (proj1 Self)
(Heads q History OnQ TimeQ) Fetch Body Cut Ga). }
destruct(classic(List.In(w2n op)log_bytes))as[IsLog|NotLog].
{ pose proof(proj1(Metered(or_intror(or_introl IsLog))))as Ready.
assert(BK:w2n bs+80<=w2n(block_key_address bs)).
{ pose proof(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
apply block_key_above_record;lia. }
exact(ordinary_log_dispatch _ q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op lower
M0 Site IsLog EqQ (Heads q History OnQ TimeQ) AtLog Ready Stack Owned Room BK Fetch Body Cut Ga). }
assert(IsStorage:(w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)launch_bytes).
{ destruct(classic(w2n op=84 \/w2n op=85 \/w2n op=255))as[Is|Outside];[now left|right].
refine(packet_switch_byte _ Writer _ NotLog _);[|tauto].
unfold stationary_writer;cbn[List.In];intuition congruence. }
pose proof(history_dispatch_ready _ s a b _ lower op 85 (store_memory (lower+1)) Root Heads StoreReady
Edge At Fetch NP Writer Body)as Writes.
pose proof(history_dispatch_ready _ s a b _ lower op 255 destruct_fields Root Heads DestructReady
Edge At Fetch NP Writer Body)as Fields.
destruct Out as(out & Init & Head).
refine(ordinary_storage_dispatch input ctxt s0 k (lower+1) s q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op
Decl M0 Site U1 P1 (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) Nib Sponge Pl Bounds KeyLog Base Room
Prefix OnQ HQ EqQ Stack IsStorage _ Writes Fields Fetch Body High PreData Ga).
intros Byte Tables Linked.
refine(ordinary_launch_pins input ctxt s0 k lower s q a b bs pl rows n bo arr tx log buf msg fence first owns _ op
Decl Root U1 P1 Query Launch (fun p len R=>Base p len(or_introl R)) Prefix OnQ _ Pre Active Storage
Site Fetch Body NP Writer Byte (proj1(proj1 Pre)) Tables Linked).
exists pc;refine(conj Iter(conj Again(conj _ (conj SameQ(conj Pc NC)))));lia. }
assert(Kind:read_memory_code a(w2n op)).
{ unfold read_memory_code.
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
exact(ordinary_memory_dispatch input ctxt s0 k s pre a b lower (w2n op) bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 U P Root At Past Time Same (Heads pre Hist On Time) Stack Kind Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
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
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as Here.
refine(ordinary_rows_resolve (set_clock k s0) lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns _ en
(path_mapped _ _ _ _ M Here) (Rows en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts) _).
intros call Reach _.
pose proof(reached_trans _ _ _ _ _ _ Here Reach)as Site.
destruct Out as(out & Init & Head).
pose proof Bounds as(BL & LB & BA & AT & AF).
exact(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P Nib Sponge Pl ltac:(lia) ltac:(lia) Base ltac:(lia) Bounds (Names _ _ Site)
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head Site)))
(reached_trans _ _ _ _ _ _ Root Site) Room). }
exact(ordinary_child_arm start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep b (path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Path) Arm Cut Ge
(ordinary_body_from_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep
Base Bounds
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Path) Sites)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same Gc.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) (reached_trans _ _ _ _ _ _ (done_epilogue_site a D) Hit))as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
refine(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Room call z v Ms Base Bounds Ev Gc _).
intro Ne.
destruct(Replay q args x ls rt v z Hit Here Enter Ev Time Same Gc Ne)as[(L & Lim & frames & Head)|Direct];[|exact Direct].
exact(ordinary_replay_at_entry a call bs pl rows n bo arr tx log buf msg fence first frames dir Same L Lim Head).
Qed.
End Driver.
End Qa00.

Module Qc1E.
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
Import Qaw Qit QmL QNX Qas QY QjH QgU QU Qd5 QjD QcX Qpj Qc6 Qbf QbF Qdl Qa4 QbA QQ QaR Qab Qer QJ Qac Qaz0 Q4l Qr1 QaD5 QtJ QGF QapA QoC QmD QaOx Qqi QpP Qdw Qaa QN Qam Qdp.
Import QaLF QaHd QG Qap Qbn.
Import Q35.
Import Q0t QYS Qhf Qi0 Qaq.
Import QHy QV1 QaY Qc1 QaQ Qae Qbk QaK QT.
Import Qazk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Import Qgu QLZ QYU.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Lemma ordinary_parent_success (start x a ep en z:state 64 HostMemory.HostMemory) r lower:
mapped x ->mapped en ->banked_buffer_head start x ->
payment_packet start bs tx msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
state_frame a=state_frame x ->evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->state_frame en=state_frame ep ->epilogue_protected x en ->
payment_finish_frames en bs tx msg fence first ->G en ->
owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(history_setter_heap bs arr tx msg fence first) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower.
Proof.
intros Mx Me Bank Packet Storage Links Geo Same Epi Kind Entry High Frames Gn Owned Room Cover Run Flow Time Heap Cells.
destruct(selected_parent start x ep en Bank Kind Entry High)
as(child & rec & parent & prev & kind & pm & rest & Chain & _).
pose proof(Storage child rec _ Chain)as Head.
refine(history_success_from_head start x a ep en z child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r
Frames (proj2 Gn) Mx Bank Chain Packet Links Geo Head Same Epi Entry
Me
(proj1(proj1 Gn)) Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
assert(Gu:G u).
{ refine(conj(registered_table_heap_frame en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me (proj1 Gn) Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
destruct(Heap u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move & Keep).
pose proof(Cells u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->history_order u w).
{ intros w Bound.
destruct Bank as(ev & slot & tail & root & stack & Ex & _).
destruct(proj1 Ex)as(_ & _ & _ & base & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & _).
destruct Cursor as(sp & Ptr & Limit0).
rewrite (proj1(proj2 High)) in Ptr by(cbn;tauto).
rewrite S0 in Ptr;injection Ptr as <-.
exists fp,top;split;[rewrite FpStep,(proj1(proj2 High)) by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High)) by(cbn;tauto);exact S0|lia]. }
split;[intros w Bound _;exact(proj2(Preserve w ltac:(lia)(Order w Bound)))|].
split;[exact(proj1(Preserve rec LowRec (Order rec(N.le_refl _))))|split].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p q I base size Rel w Cell.
destruct Reserve as(O & R & Seg).
destruct(Seg p q I base size Rel)as(Held & Above).
refine(Keep O (Pass O R) base size w Held _ Cell).
destruct Geo as(_ & _ & _ & Tx & _).
destruct R as(h & os & fs & ws0 & _ & _ & _ & _ & TF & FM & _);lia.
Qed.
End Driver.
End Qc1E.

Module Qc1F.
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
Import Qaw QkP QGL QaDX QaNu Qa0K Qgu Qas QY QgU QU Qd5 Qh3 QjD QcX Qc6 Qaq Qih Qdl QaK Qa4 QQ QcQ QzB QJ Qac Q4l QcFu QLZ QtK QaOx QbbX QaSS QYS QaOw Q1y QZF QpP Qtr Qhf QaQ QN QbD QvY Ql7 Qdp Qae.
Import QRh QdP.
Import QNX QmL Qpj Qqi QaA9 QhY Qcx Qi0 Qyb QC0.
Import HostMemory.
Open Scope N_scope.
Import ListNotations.
Import QTC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Lemma parent_cache_after (start x ep en:S) bs pl rows n bo arr tx log buf msg fence first child rec parent prev:
banked_buffer_head start x ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame en=state_frame ep ->epilogue_protected x en ->
payment_packet start bs tx msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
finish_entry_facts en child rec parent prev ->
(forall w q,live_cache x w q ->live_cache en w q) ->
forall mid:S,(forall a,w2n child+280<=w2n a ->memory mid a=memory en a) ->
(forall w q,live_cache mid w q ->live_cache en w q) ->
forall previous,packet_cache_gap msg mid [(parent,previous)].
Proof.
intros Bank Kind Entry High (Full & Floor & Own & Order) Storage Facts Carry mid Words Back previous.
destruct(selected_parent start x ep en Bank Kind Entry High)
as(kid & slot & pr & last & tag & pm & tail & Chain & _ & _ & _ & _ & _ & Ahead & Fr & _ & Child & Key & Saved & _).
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Kid & K & S0 & _).
unfold active_child in Child;rewrite Kid in Child;injection Child as <-.
rewrite K in Key;injection Key as <-;rewrite S0 in Saved;injection Saved as <-.
destruct(Storage child rec _ Chain)as((ws & item & _ & _ & Cache & _) & _ & Gap & _).
pose proof(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own)) child rec _ Chain)as All.
destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent last (or_introl eq_refl))as Before.
intros w q Curr p r [Eq|[]] b len Alloc;injection Eq as <- <-.
destruct(live_cache_unique en ws item w q (Carry ws item Cache) (Back w q Curr))as[-> ->].
refine(Gap All ws item Cache parent last (or_intror(or_introl eq_refl)) b len _).
refine(packet_headers_preserved x mid parent last Fr Before _ b len Alloc).
intros a A Low.
destruct Cache as(hp & H & _).
destruct(active_cell_classify x parent last hp a (full_pair x parent last Before) Fr H A)as[Low0|[Older _]];[lia|].
exact(eq_trans(Words a ltac:(lia))(proj1 High a Low)).
Qed.
End Qc1F.

Module Qauv.
Import QaCF.
Import Qc1e QdAS QrA Qbfv QVW Qahn Qa7.
Import QdAY Qaz0 QcFx Qra QapA Qc5 Qit QC0.
Import Qa00 Qdl.
Import QbZq QtK QCj Qr1 Qdv Qav Qeq QBa QaLA.
Import QcqL QJJ Q38.
Import Qvf.
Import QaZB Q6Z Qnh.
Import QaE8 Qdm QvH Qaq.
Import Qc1u Qm9 Qh4 Qae.
Import Qc1w.
Import Qb63.
Import Qc1x QiY.
Import Qa7p QrJ QdJ Qap.
Import Qaa.
Import Qc1y Qc1z Qc1A QsA QmQ Qr8 BBCopy QtI Qaz.
Import QaQ5.
Import Qc1D Qb60 Qhu Qai Qgu QbF QbA Qa4 QjH.
Import SourceSemantics.
Import Qas3 Qd5 Qas Qaw Qbn.
Import Qa7o QpP.
Import QcF6.
Import Qan.
Import QU QN.
Import QaT Qbf QJ Qab.
Import Qff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qit Qah Q5Y Qur QbM QaK QQ QaR QaN Qer Qac QtJ Qwm Qlp Q5X Qdw Qhg QBT QN QaF Qad Qbk Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QavP Qb1 QdF QbA QbF Qmq QcY QiR QaB Qct Qaa Qaf Qac Qae Qaq QaF QaN.
Import QmD.
Import HostMemory.
Import Q38 QpM QnX Qik QF0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaDl.
Import QgU QaIK Q4g Qpj QjH QDw Qarp Qcz Qqt.
Import Qaw Qit Qas QT Qd5 Qbn QKR QB3 Qre QQ Qab QeM Qan QJ Qii QaCc QaQ2 QaT8 QGF Q5B Qdw Qhg QN Qao QadY Qdp.
Open Scope N_scope.

Import alignment.
Import Qbb4 Q7Z QaKR QayP.
Import QYU Qazk QmL.
Import Qaz.
Import Qc1E Q4l.
Import Qc1F QblW Qcx.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

 
Definition ordinary_head_inputs (s:S) :=
(forall u,live_history G s u ->enters_loop frame_guard u=true ->lower+1<=clock u ->
ordinary_storage_entry start s u bs pl rows n bo arr tx log buf dir msg fence first owns G) /\
payment_meter_origin s (lower+1) G.

Lemma ordinary_head_adapter s:mapped s ->creation_journal_bounds bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
(forall en,reached driver s QcX.finish_body en ->history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells) ->
(forall en,reached driver s QcX.finish_body en ->history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(history_setter_heap bs arr tx msg fence first)) ->
(forall en,reached driver s QcX.finish_body en ->history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(ordinary_setter_low start bs)) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
ordinary_head_inputs s ->
ordinary_cache_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M Bounds Owned Room Publish Heap LowKeep Base InputGap (Heads & Meter).
split.
{ intros u Hist On Cut;exact(proj1(proj1(proj1(Heads u Hist On Cut)))). }
split.
2:{ intros a b op At Fetch NP Stack Body Cut Origin Ga Edge pre Prefix Hist On Time Same.
split;[intro;exact(Heads pre Hist On ltac:(lia))|].
intros Kind;apply(Meter pre Prefix On Time Hist a op Same At Fetch);tauto. }
intros a b At D E Cut Origin Ga.
pose proof Origin as(pre & Prefix & On & Tick & Eq & Hist).
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre (eq_sym Eq) Ga)as Pre.
destruct(Heads pre Hist On Tick)as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof Active as(((ev & rec & tail & root & stack & X & Nest & Spill & _) & _) & _ & _ & Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_ & _ & _ & _ & _ & _ & Caller & _).
pose proof(proj1 X)as(EvHead & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
split.
2:{ intros ep Epi Kind Path Arm Ge en r z Here Edge Entry Run Flow End Gn Stack child slot parent prev Layout.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Data.
pose proof(caller_table_links_frame pre a Eq Caller)as Ca.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Bounds Ca Data Epi)as(Links & Protected & _).
pose proof(caller_table_links_frame ep en Entry Links)as Cen.
pose proof(payment_finish_head start pre a ep en bs tx msg fence first (proj1 Ma) Eq (proj1(proj1 Active))
(payment_active_key bs tx msg fence first pre (proj2(proj1 Active))) Epi Kind Entry Protected)as Frames.
assert(Child:child_message_links en child msg).
{ destruct(Journal Prefix Pre a Eq)as(_ & _ & _ & _ & Warm & _ & _).
destruct Warm as(kid & idx & aa & ak & Fc & _ & _ & (Ev & _) & _ & _ & L).
pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
unfold active_child in Ev.
change(FLOOKUP(globals(state_frame en))(strlit "ev")=Some(ValWord child))in Act;rewrite Entry in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 Protected))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as <-.
exact(child_message_links_frame ep en kid msg (f_equal memory Entry)
(history_epilogue_child a ep bs pl rows n bo arr tx log buf msg fence first _ floor kid Ma Bounds Ca Data Epi Fc L)). }
pose proof(history_limit_same pre a dir (w2n tx) Eq (covered_limit _ _ _ _ _ Cover))as Limit.
pose proof(history_epilogue_start bs pl rows n bo arr tx log buf dir msg fence first a ep _ floor ws packet (w2n stop-w2n packet)
Ma Ca Bounds Data (proj2(proj1 Ga)) Limit Epi)as Seed.
pose proof(mapped_preserved _ _ _ _ Epi Ma)as Mep.
pose proof(history_start_frame bs pl rows n bo arr tx log buf dir msg fence first ep en Mep Entry Seed)as SeedEn.
assert(Sizes:forall b len,owns b len ->88<=w2n b /\24<=len).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low & Size & _);auto. }
assert(Reads:covered_reads dir (w2n arr+128) (w2n tx) owns en).
{ apply(covered_same _ _ _ _ ep en Entry).
refine(covered_epilogue dir tx (w2n arr+128) owns a ep bs pl rows n bo arr log buf msg fence first _ floor Ma
Ca Bounds Data Epi Sizes (covered_same _ _ _ _ pre a Eq (covered_incl pre _ _ _ _ _ Incl Cover))). }
pose proof(epilogue_trans pre a en (epilogue_frame pre a Eq) (epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as Through.
assert(Order:history_order en child).
{ pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
unfold active_child in EvHead,Act.
rewrite (proj1(proj2 Through))in Act by(cbn;tauto).
rewrite EvHead in Act;injection Act as <-.
destruct(proj1 X)as(_ & _ & _ & base & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & Above).
exists fp,top;split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact F0|].
split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact S0|exact(conj Ord Above)]. }
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Here))as FinishAt.
assert(Mpre:mapped pre)by(change(mapped(state_frame pre));rewrite <-Eq;exact Ma).
pose proof(ordinary_parent_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start pre a ep en z r lower Mpre (path_mapped _ _ _ _ M FinishAt)
(proj1(proj1 Active)) (proj1(proj2 Active)) Storage Caller Bounds Eq Epi Kind Entry Through Frames
(conj(proj1 Gn)Cen) Owned Room Base Run Flow ltac:(lia) (Heap en FinishAt) (Publish en FinishAt))as Packed.
pose proof(epilogue_cache_clear start a ep bs pl rows n bo arr tx log buf dir msg fence first floor packet _
Ma Ca Bounds Data Limit (proj1(proj2 Ga))(proj2(proj2 Ga)) Epi)as(Gap & Carry).
assert(Live:forall w q,live_cache pre w q ->live_cache en w q).
{ intros w q Initial;change(live_cache(state_frame en)w q);rewrite Entry.
apply Carry;change(live_cache(state_frame a)w q);rewrite Eq;exact Initial. }
pose proof(parent_cache_after start pre ep en bs pl rows n bo arr tx log buf msg fence first child slot parent prev
(proj1(proj1 Active)) Kind Entry Through (proj1(proj2 Active)) Storage (proj1 Layout) Live)as EntryGap.
refine(child_rows_at_entry start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
en child slot parent prev r z Run End Reads Bounds SeedEn Sizes (proj1 Layout) Frames Order Owned Room (proj1 Gn)
(Publish en (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Here))) Base InputGap Cen Child Packed EntryGap
(proj2(proj2 Gn)) (Heap en FinishAt) (LowKeep en FinishAt) _).
intros site x args ls Lex Call.
pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _ & _ & _ & Fr & _).
assert(Ae:active_child ep child)by(change(active_child(state_frame ep)child);rewrite <-Entry;exact Act).
exact(replay_operand ep (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log buf dir msg fence first floor
Mep Bounds Links (proj1(proj2 Ge)) Gap Seed
(operand_heap_frame ep x _ eq_refl (@child_restore_prefix HostMemory.HostMemory ep child site x args Mep Ae Fr
(reached_trans _ _ _ _ _ _ Here (lreach_reached _ _ _ _ Lex)) Call))). }
intros q args x ls rt v z Hit Here Enter call Ev Time Same Gc Ne.
right;exact(ordinary_replay_at_entry pre call bs pl rows n bo arr tx log buf msg fence first _ dir
(eq_trans Same Eq) Caller (covered_limit _ _ _ _ _ Cover) (Storage ev rec tail Chain)).
Qed.
End Driver.
End Qauv.

Module QdA3.
Import Qbl Qce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import QafA QaeI QZa QFF Qjv QaW QiL Qag.
Definition auth_start (p:prog 64):=match p with
| Dec k _ _ _=>bool_decide(k=strlit "auths")
| _=>false end.
Local Example outside_auth_start:forallb(excluded_entry auth_start sender_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example checked_auth_prefix:before_setter auth_start pure_statement (preserves_key journal_key 10) deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem prefix_journal_count {F}(en gate:state 64 F):
mapped en ->reached deleg_body en after_set_for gate ->
FLOOKUP(globals gate)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M R.
assert(Hit:auth_start after_set_for=true)by reflexivity.
pose proof(marked_delegation_lexical auth_start en gate _ outside_auth_start (proj1 M) R Hit)as Visit.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)journal_key=FLOOKUP(globals en)journal_key).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->P x ->P y).
{ intros x y Eq E;unfold P in *;now rewrite (f_equal snd Eq:globals y=globals x). }
refine(before_setter_sound auth_start pure_statement (preserves_key journal_key 10) deleg_body en P Same _ _ _ checked_auth_prefix
en after_set_for gate (lr0 _ _) eq_refl Visit Hit).
- intros q Pure x o z Path Live E Good;pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
exact(Same x z (arithmetic_read_only_sound no_reads no_reads_sound q Pure x z o(proj1 Mx) E) Live).
- intros q f xs Off Write Here x body ls rt o z Path Live (vs & Args & Look & Tick) E Good.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
rewrite (proj1 Mx) in Look.
exact(eq_trans(preserves_key_sound journal_key 10 f Write vs body ls rt Look (set_locals ls(dec_clock x)) z o (proj1 Mx) E) Live).
Qed.
End QdA3.

Module QbTA.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qa1G Qa1H Qakt QRc QPR Qfe.
Import Qbh Q7l Qbw QaKA QkL Qah QiM Qeh Qac.
Import Parameters SourceSemantics.
Import QaG Qa9H QagT QdI QkK Qep.

Import Qaif Qqr QjC Qh7.
Import Qan QVX Qoj Qbp QiO.
Import asm.
Import panLang.
Import Qa5 QMa Qajg Qnb Qaq Qe8 Qei QaA.
Import extra.
Import QxD QabA Qhx QcU.
Import Qbs Qbg QVw Qt8 Qbl.
Import QbsS.
Import QZa QbC QaY.
Local Opaque evaluate guest_table.
Import QFF QdA3 QiL.
Local Opaque authorizations_loop.
Theorem authorization_count_cut {F}(s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
ordinary_recipient_cells s msg bs ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists written second stop head last te ben auths count r,heap_ptr_at s written /\sourceBase<=w2n written /\w2n written+88<=w2n second /\
table_state_in head prefix_base written 20 24 second /\created_table head second stop 20 24 /\scan head /\written_frame s head written /\
FLOOKUP(globals head)journal_key=FLOOKUP(globals s)journal_key /\
reached deleg_body s authorizations_loop head /\evaluate(authorizations_loop,head)=(r,last) /\launch_flow r /\clock t<=clock last /\state_frame t=state_frame last /\
gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\gas_cell head te 144=Word auths /\gas_cell head te 152=Word count /\
has_word head(strlit "written")written /\has_word head(strlit "set_for")second /\
has_word head(strlit "msg")msg /\has_word head(strlit "te")te /\has_word head(strlit "benv")ben /\
has_word head(strlit "auths")auths /\has_word head(strlit "n")count /\has_word head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(fresh_authorization_pair deleg_body s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec (reached_root _ _) Run)
as(tab & second & stop & gate & outer & te & ben & H & Base & Order & St & New & Sg & Fg & Site & Tail & Frame & Tv & Bv & W & Sf & Lm & Lt & Lb).
pose proof(prefix_journal_count s gate M Site)as Key.
rewrite authorization_loop_shape in Site,Tail.
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ Site Tail)as(auths & u & ReadA & At1 & R1 & F1).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At1 R1)as(count & v & ReadN & At2 & R2 & F2).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At2 R2)as(i & last & I & At3 & R3 & F3).
injection I as <-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in * end.
assert(At:reached deleg_body s authorizations_loop head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(authorizations_loop,head))as[r z]eqn:E.
assert(Exit:launch_flow r /\state_frame t=state_frame z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first [reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_ <=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _ <-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow & Finish).
assert(Time:clock t<=clock z)by(pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(frame_operand_cell _ _ _ _ ReadA)as(a & La & A);change(has_word gate(strlit "te")a)in La;unfold has_word in La,Lt;rewrite Lt in La;injection La as <-.
destruct(frame_operand_cell _ _ _ _ ReadN)as(a & La & Nn);unfold has_word in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as <-.
assert(Sh:scan head)by(exact(registered_scan_same_data gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns (path_mapped _ _ _ _ M Site)
eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact Key|].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold has_word in *;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
End QbTA.

Module QGB.
Import QaQ6.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qaw QY Qd5 Qps QaGt Qcg QEe QpJ QaE Qrt QoG Qxp QaD Qa2 Qahd QaH Q5y Qar QaJ Qbe QaS QoJ.
Open Scope N_scope.


Import QGr Q7Z QoW Qj4 Qb2 Qeh QcF QcV QwI Qre QaQ Qamg.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma owner_cache_clear (s:S)bs arr tx log:
owner_journal s tx log ->cache_journal_clear s bs arr tx log.
Proof.
intros(_ & rn & Name & _ & Targets) world item Ready Placed b len Seg Up Late count i hp r N Lt Slot H R No.
pose proof(eq_trans(eq_sym Name) N)as Same;injection Same as <-.
destruct(Targets i Lt)as(tab & key & val & Cell & _ & _ & off & Member & (_ & At)).
rewrite Slot in Cell;injection Cell as <-.
exfalso;apply No;exists off;split;[cbn in Member|-*;tauto|exact At].
Qed.

Definition untouched_storage (s:S) tx fence:=
storage_before s tx fence /\forall tab,gas_cell s tx 32=Word tab ->gas_cell s tab 64=Word(n2w 1).

Theorem untouched_storage_rows (s:S)bs pl rows count bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->untouched_storage s tx fence ->owner_journal s tx log ->
exists address,floored_live s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx).
Proof.
intros Active Base LogBound Names Cold Journal.
destruct(fresh_storage_rows s bs pl rows count bo arr tx log builder msg fence first Active Base LogBound Names Cold Journal)
as(address & prior & (rn & State) & Floor).
exists address,prior;split;[exists rn,[];exact State|exact Floor].
Qed.
End QGB.

Module QTx.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qaw QY Qd5 Qps QaGt Qcg QEe QpJ QaE Qrt QoG Qxp QaD Qa2 Qahd QaH Q5y Qar QaJ Qbe QaS QoJ.
Open Scope N_scope.


Import QGr Q7Z QoW Qj4 Qb2 Qeh QcF QcV QwI Qre QaQ Qamg.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QGB QzL Qbk QaX QZ.
Import lemmas.

Lemma initial_untouched_storage (s:S)bs tx fence:
cold_message_rows s bs tx fence ->storage_before s tx fence ->untouched_storage s tx fence.
Proof.
intros(old & fresh & _ & Tr & Ready) Storage;split;[exact Storage|].
intros tab Slot.
destruct Storage as(addr & _ & (_ & Field) & Empty & _).
rewrite Slot in Field;injection Field as <-.
destruct(row_binding_member s tx _ _ (Build_record_table 32 20 24 8) Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & (_ & Cell) & _).
change(gas_cell s tx 32=Word(table_address outer))in Cell.
rewrite Slot in Cell;injection Cell as ->.
assert(I:List.In outer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ready outer I)as R.
pose proof(cold_storage_count s fence outer R Empty)as Zero.
destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & [(Lay & Head & _)|(pos & next & ((Lay & _) & _) & Range & Twice)]).
- exact(proj2(Head 64 _(or_intror(or_introl eq_refl)))).
- destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _).
rewrite(proj2 Zero)in Count;injection Count as <-;change(w2n next=2*0)in Twice;lia.
Qed.

Lemma untouched_at_open (s en after:S)bs tx fence packet stop h:
cold_message_rows s bs tx fence ->storage_before s tx fence ->w2n fence<=w2n packet ->
table_heap_frame s en packet stop ->table_heap_frame en after h h ->untouched_storage after tx fence.
Proof.
intros Cold Storage Below [P Q _ [Grow _] _ T D _ K] [Q' _ _ _ _ T' D' _ K'].
pose proof(eq_trans(eq_sym Q)Q')as E;injection E as <-.
assert(Keep:forall a,w2n a+8<=w2n fence ->memory after a=memory s a)
by(intros a Fit;rewrite K' by lia;apply K;lia).
split.
- exact(carried_storage_before s after tx fence Storage(eq_trans D' D)(eq_trans T' T)(fun a _=>Keep a)).
- pose proof(proj2(initial_untouched_storage s bs tx fence Cold Storage))as Next.
destruct Storage as(addr & _ & (_ & Field) & _ & Floor & Bound).
intros tab Slot;unfold gas_cell in *.
rewrite Keep in Slot by(rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia).
rewrite Field in Slot;injection Slot as <-.
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia).
exact(Next _ Field).
Qed.

 
Definition storage_header_frame (s t:S) tx:=
forall tab,gas_cell s tx 32=Word tab ->
gas_cell t tx 32=Word tab /\gas_cell t tab 56=gas_cell s tab 56 /\
gas_cell t tab 64=gas_cell s tab 64.

Lemma untouched_by_frame (s t:S)tx fence:
untouched_storage s tx fence ->storage_header_frame s t tx ->
memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
untouched_storage t tx fence.
Proof.
intros ((tab & _ & (Dom & Field) & Root & Bounds) & Next) Frame D T.
destruct(Frame tab Field)as(Link & Rt & Cursor).
split.
- exists tab;split;[exact T|split;[split;[now rewrite D|exact Link]|]].
split;[unfold root_known_empty;now rewrite Rt|exact Bounds].
- intros q Slot;rewrite Link in Slot;injection Slot as <-.
rewrite Cursor;exact(Next _ Field).
Qed.
End QTx.

Module QMb.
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
Import QbN QY QHG QFE QZ QaE QoG QiL QGr QIk QN Qam Qar QaJ Qad QaS Qdp.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import QCo Qbk QaQ Qq7 QIe.

Import QaBX QaGY Qa2 QaD Qbe QGB QTx QoJ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_outside_message (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->untouched_storage e tx fence ->
fee_links tx log site /\untouched_storage site tx fence.
Proof.
intros Group Owned H Last Grow Bs Ts D B Keep Below Key (Links & OldJournal) St.
pose proof Group as(h & _ & fresh & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n a+8<=w2n fence ->memory site a=memory e a)
by(intros a Fit;apply Keep;[lia|now left]).
split.
2:{ refine(untouched_by_frame e site tx fence St _ D (eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold gas_cell;apply Low;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(payment_links_interval e site bs tx msg fence first hp top owns fence (w2n first-w2n fence)
Group H Last Grow (N.le_refl _) (or_introl Owned) Bs Ts D B _ Links).
intros a End Away;apply Keep;[exact End|lia].
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(row_binding_member e tx _ _ spec Tr Tin)as(xs & q & ys & _ & (Dom & _) & _).
assert(Slot:leaf_table_slot e tx(record_offset spec)(table_address r))by(split;[exact Dom|now rewrite Off]).
pose proof(runtime_tx_row_owned e bs tx msg fence first owns hp spec r Group H Tin Slot (proj1 T)
fence (w2n first-w2n fence) b len Owned Seg)as Away.
unfold contained_word in In;unfold segment_apart in Away;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QMb.

Module Qaeb.
Import lemmas.
Import Qu8 QMb QCo QGB QoG QiL QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QmU QY QT Qah Qca QiQ QU Qk9 Qtt QdM Qbn Qcm QZ Qaq Qbg QgZ QaK Qep Qa4 QQ QaR Qd2 Qet Qrq QZZ Qt8 Qab Qbz Qh7 Qvg QfA Qan QJ QaY Qbt Qag QkK QdI QgP QeO Qaa QaQ QN QG Qdd Qad Qbs QxX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QaVF Qam2 Q54 Qwn Qli QpM QnX Qae.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+journal_bytes<=w2n tx.
Definition depth_journal (s:S):=
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s /\
fee_links tx log s /\untouched_storage s tx fence.

Lemma depth_journal_frame (s t:S):
frame_record ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_journal s ->depth_journal t.

Proof.
intros Rec Region Ms Gl Dom Byte Keep (D0 & Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp & old & fresh & warm & Ptr & Al & Max & _ & _ & Fm & Msg & End & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _) ltac:(now rewrite Gl) ltac:(now rewrite Gl) Dom Byte _ Bound ltac:(now rewrite Gl) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.

Theorem depth_journal_calls (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
depth_journal en ->owns fence(w2n first-w2n fence) ->
evaluate(depth_prepare,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->depth_journal call ->depth_journal y) ->
depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:preserves_phrase depth_prepare en depth_journal depth_prepare).
{ refine(depth_prepare_from_two_calls_hi en ev msg depth_journal M A R C (proj1(proj2(proj2(proj2(proj1 Seed)))))
(fun s t=>depth_journal_frame s t R Own) _).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(entry_reached depth_prepare en site x f args body ls rt At Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia) _).
exact(depth_journal_frame x (set_locals ls(dec_clock x)) R Own (path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl (fun _ _ _=>eq_refl) Dx). }
apply(Plan en r z (reached_root _ _) Seed Exec);destruct r;exact Flow || contradiction.
Qed.
End Depth.
End Qaeb.

Module Qbt6.
Import QaE.
Import QKE Qaeb QMb QoG QiL.
Import QEX QagJ.
Import Qatu Qaw0 Qbn Qhq Qa9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRS Qbg QZ QaK Qac Qaa Qae QHg Qa4 QZf QmU Qjv Qbl Qag Qce Qd2 Qk9 QeR Qbt QHA QbC Qca Qaq Qfc QaC QaI Qaj QY QU Qcm Qah QJ Qan Qaf Qab QQ Qbo QG QN QT QbK QcD Qc7 Qao.

Open Scope N_scope.
Local Opaque evaluate.

Import QZZ QkK QdI Qep QaQ QgP Qfe Qam Qfa Quc QLm QakY QdM QeM Q5V Qhx Qby QgK QaW Qad Qbj Qa2 QCe QCf.
Import Qpl Qatc.
Import Qbl Qaiy QT QafM QvJ Qns Qbo QaK QbC QQ QHC Qab QJ Qag QeR QN Qhl Qao.

Import extra.
Local Opaque evaluate guest_table.
Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qhl.global_env F (arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd (arithmetic_reader_sound 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check (arithmetic_reader 12) b=true).
{ unfold fee_entry in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "charge_state_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.


Import Qu8 Q54 Qam2 Qzu Qli QpM QaY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Theorem phased_dispatch_journal (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(dispatch_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall gate,reached dispatch_body en dispatch_alloc gate ->P gate ->dispatch_warm_header gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->calls_here site f args ->
reached dispatch_body en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t
Rec Reg Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
(forall k,List.In k (strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
gas_cell t ev 112=gas_cell s ev 112 ->Live R t).
{ intros R Reg s t Ms (((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St) hp top i Hi AA AK A B Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R (proj1 Gr) Reg Ptr Top (proj1 Span)
_ _ Dom Byte _ LogBefore Count Fee St);try (apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h & _ & _ & _ & Ptr0 & _ & _ & _ & _ & Lo & Fit & End & _).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite frame_slot_offset in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(registered_scan_message_field s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i
Hi AA AK Ms Gr Ix Reg Ptr Top Al Span (fun k I=>Keys k(or_intror I)) Dom Byte Keep).
- split.
+ refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i
Ptr Top Al Span Hi AA AK (Keys _ (or_introl eq_refl)) _ Dom Byte Keep Cold Cache).
intros k [-> | ->];apply Keys;cbn;tauto.
+ refine(transfer_fields_message_write s t bs tx msg fence first addresses hp top i ev R (proj1 Gr) Reg
Ptr Top (proj1 Span) Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall (R:word 64->N->Prop) initial root extra mark,
R fence(w2n first-w2n fence) ->
reached dispatch_body en root initial ->
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) ->
(forall q,extra q=true ->preserves_phrase root initial (Live R) q) ->
site_invariant_check (fun q=>extra q ||dispatch_scan_leaf q)(fun q f=>outside_copy f &&mark q f)root=true ->
preserves_phrase root initial (Live R) root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(mapped_site_invariant_check root initial (Live R) _ _ root (path_mapped _ _ _ _ M Origin) Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply orb_true_iff in Test as[Pure|Store].
+ exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound q Pure s t o (proj1 Ms)Run) Dom Byte Prior).
+ pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(SiteEv:active_child s ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
* destruct q;try discriminate Msg;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_message_offset _ _ Msg)as(i & Inside & ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(dispatch_message_store_argument en s ev msg _ (proj1 M) Active Slot Link At Msg)as Named.
destruct(QakY.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body FEMPTY dispatch_message_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Msg v V)as[w ->].
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al (conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a _;exact(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))a).
-- unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Room & Top & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as <-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite frame_slot_offset in E by lia;lia.
* destruct q;try discriminate Frame;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_frame_offset _ _ Frame)as(i & Inside & ->).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr _ Al (conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(store_above s t _ _ (ev+n2w i)%w scratchStart Ms (gas_address_eval s _ ev i SiteEv)
ltac:(rewrite frame_slot_offset by(destruct Cells;lia);pose proof(proj1 Rec);lia) Run a ltac:(lia)).
-- destruct(QakY.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Frame v V)as(w & ->).
unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (gas_address_eval s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite frame_slot_offset in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cur:active_child x ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs & Args & Lookup & Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx (arithmetic_reader_sound 8 f Reader vs body ls rt Lookup (set_locals ls(dec_clock x)) y o (proj1 Mx) Run) Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(quiet_call_finishes_as_return x y _ args body ls rt o (proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(alloc_call_frame x y args body ls rt ret (proj1 Mx) Enter Run)as(h & nb & Hp & _ & _ & Mem & D & B & _ & G & Top & Fit & End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as <-.
refine(Move x y Mx Prior h (heap_next h nb) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hp Top (aligned_heap_next h nb)
ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate)) _ D B (fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m (ev+n2w 112)%w)Mem)).
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(dispatch_writer_classes f Mut)as[Fee|Data].
+ pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look (set_locals ls(dec_clock x)) y o (proj1 Mx) Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:heap_ptr_at y hp)by(unfold heap_ptr_at;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq) Dom Byte _ _).
* intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(run_memory_cell body(set_locals ls(dec_clock x))a (proj1 Mx)
(below_frame_fee_footprint x _ _ _ _ _ ev a (proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
* exact(run_memory_cell body(set_locals ls(dec_clock x))(ev+n2w 112)%w (proj1 Mx)
(separated_fee_writes x _ _ _ _ _ ev _ (proj1 Mx)Cur (message_outside_fee_words ev Rec) Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
+ pose proof(entry_reached dispatch_body en site x f args body ls rt At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y (Phase site f x Visit0 Mark) Data NoCopy Here At Enter Run Good ltac:(lia) Cur
(Same x (set_locals ls(dec_clock x)) Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:preserves_phrase dispatch_body en P dispatch_alloc).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & FloorH & _).
destruct(dispatch_allocated_copy s t h o Ms Ptr Max Run Good)
as(mid & last & Visit & Named & Tail & End & Top & Fit & G & Dom & Byte & Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h (heap_next h(n2w 24)) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top (aligned_heap_next _ _) ltac:(lia) (G journal_key ltac:(discriminate)) _ Dom Byte (fun a Bound _=>Words a (or_introl Bound)) _).
2:{ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(mapped_preserved _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml (f_equal (@memory_globals _) End) (f_equal (@memaddrs _ _) End) (f_equal (@be _ _) End)).
set(top:=heap_next h(n2w 24))in *.
set(R:=add_interval owns h top).
assert(Expanded:runtime_tables_owning mid bs tx msg fence first R).
{ refine(reserved_tables_across_fresh_region s mid bs tx msg fence first h top owns _ _ (proj1(proj1(proj1(proj1 Prior)))) Ptr Top (aligned_heap_next _ _) ltac:(lia)
(G (strlit "bs") ltac:(discriminate)) (G (strlit "ts") ltac:(discriminate)) Dom Byte (fun a Bound=>Words a(or_introl Bound))).
intros b len [Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_ & Cat) & Sep) & Rest) & Extra);exact(conj(conj(conj(conj Expanded Cat) Sep)Rest)Extra). }
assert(Copied:copied_warm_header mid ev msg).
{ exact(allocated_warm_header s mid ev msg bs tx fence first h owns (proj1(proj1(proj1(proj1 Prior))))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached dispatch_copy_rest mid site x ->dispatch_buffer_site site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid dispatch_copy_rest (fun _=>false) dispatch_buffer_site (or_introl Region) To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans) mid o last (reached_root _ _) Stage Tail Good)
as((((Rt & Cat) & Sep) & Rest) & Extra).
exact(conj(conj(conj(conj(runtime_table_restriction last bs tx msg fence first R owns (fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:preserves_phrase dispatch_body en P dispatch_body).
{ refine(Check owns en dispatch_body copy_leaf dispatch_outer_site Region (reached_root _ _) _ _ (proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z (reached_root _ _) Initial Exec);destruct r;exact Flow || contradiction.
Qed.
End Dispatch.
End Qbt6.

Module QboE.
Import Qaeb QMb QoG QiL QaE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu Qa4 Qay Qaap Qacs Q5t QjC Qqr Qnb Qat QJ QQ QeR QaQ QgP Qfe Qam QkK QdI Qep Qae Qad Qbj Qa2 QZ QU QbK Qab Qak QN QT QHA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qu8 Q54 Qam2 QhK Qfa Qaa Qan Qaj Qaq QY Qbk Qbg.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap_journal (en x z:S) site args body ls rt r:
mapped en ->dispatch_order en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached dispatch_body en site x ->calls_here site(strlit "compute_jumpdests")args ->
QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow (((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At (observe_call _ _ _ Here (or_introl eq_refl)))
as((fp & sp & Fp & Sp & Range & Upper) & (h & fp0 & sp0 & (_ & Fp0 & Sp0) & _ & _ & Floor & _)).
rewrite Fp in Fp0;injection Fp0 as <-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look call z ex (proj1 Mx) Eval). }
destruct(bitmap_call_length x z args body ls rt v Mx Enter Eval)as(len & -> & N & Fit).
destruct(compute_jumpdest_footprint call z len fp sp v (proj1 Mx) N Fit Fp Sp Range Eval)as(bm & _ & Base & End & G & Keep).
pose proof(proj1 Gr)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Top:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)
by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns (proj1 Gr) Region Ptr Top
(N.le_refl _) _ _ D B _ LogBefore _ Fee St);try (rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(registered_scan_handler_field call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al (conj(N.le_refl _)Max) _ D B W).
intros k [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+ refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al (conj(N.le_refl _)Max) ltac:(lia) ltac:(lia) ltac:(lia) _ _ D B W Cold Cache).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* intros k [-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+ refine(transfer_fields_message_write call z bs tx msg fence first addresses hp hp 48 ev owns (proj1 Gr) Region
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) D B _ W _ Fields).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* unfold gas_cell;apply Keep;right;lia.
Qed.
End Dispatch.
End QboE.

Module QbN9.
Import Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q12 Qas Qaw QaH Qbh Qaks Qcs Qfd Qarg QkB Qam Qar QaS Qa2 Qbj QbL Qad QY QaX QZ QaJ QU Qbn Qi4 Qbe Qbw QaG.
Import lemmas.
Import QkL Qbh QkB QeS Qa3 QqW QuJ Qbd.

Import QIA QoJ Qcg Q5y.
Import pan_commonProps.
Import Qbwm QLk.
Import Q2P QafL Quz QbV QjS.

Import HostMemory.
Import QatD QGB.
Theorem mark_keeps_untouched (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>record_offset row<>32|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
untouched_storage s tx fence ->gas_cell t tx 32=gas_cell s tx 32 ->
untouched_storage t tx fence.
Proof.
intros R Member Different Slot M T K V Run ((tab & TxName & (Dom & Field) & Root & Below & End) & Next) Preserve.
split.
- refine(mark_keeps_storage s t bs tx msg fence first owns in_block row dst key value ret R Member Different Slot M T K V Run _ Preserve).
exists tab;exact(conj TxName(conj(conj Dom Field)(conj Root(conj Below End)))).
- intros a Name;rewrite Preserve,Field in Name;injection Name as <-.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fresh peer Tx InPeer)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:match in_block with Some false=>row<>peer|_=>True end)by(destruct in_block as[[]|];try exact I;intros ->;apply Different;reflexivity).
pose proof(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl (proj1(proj1 Gr q Iq)) M T K V Run)as Keep.
change(gas_cell s tx 32=Word(table_address q))in Sl;rewrite Field in Sl;injection Sl as ->.

unfold gas_cell.
rewrite(Keep _ 88 _ (or_introl(conj eq_refl eq_refl)));[exact(Next _ Field)|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
End QbN9.

Module QbOa.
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
Import QbN QY QHG QFE QZ QaE QoG QiL QGr QIk QN Qam Qar QaJ Qad QaS Qdp.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import QCo Qbk QaQ Qq7 QIe.

Import QaBX QaGY Qa2 QaD Qbe QGB QTx QoJ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QatD QbN9 Qke Qa9J QQ Qaf Qaa QU QaG Qbw.
Theorem mark_keeps_rollback (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->

owns tx 72 ->owns log journal_bytes ->
owner_journal s tx log ->untouched_storage s tx fence ->
owner_journal t tx log /\untouched_storage t tx fence.
Proof.
intros Group Member Side Slot M T K V Run Tx Log OldJournal St.
pose proof Group as(hp & _ & fresh & _ & H & Al & Max & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _ & _ & _ & Bounds).
destruct(setter_layout_globals s t hp ret M H Al Max Run)as(_ & (top & Last & At & Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns in_block row dst key value ret
Group Member Slot M T K V Run))as Keep.
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72 _ Tx).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
2:{ refine(mark_keeps_untouched s t bs tx msg fence first owns in_block row dst key value ret
Group Member _ Slot M T K V Run St (Cells 32 ltac:(lia))).
destruct in_block as[[]|];try exact I;cbn[List.In]in Side;lia. }
destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals t)journal_key=Some(ValWord n))
by(rewrite(set_journal_globals s t _ (proj1 M) Run _ (or_introl eq_refl));exact Count).
destruct(Bounds _ _ Log)as(_ & _ & Below).
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply(Keep log journal_bytes _ Log).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c s t tx log hp n top n H Count (N.le_refl _) Old Last (proj1 Grow) Next D B _ Cells _).
* intros off r I Field Ready b len x Seg In.
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(List.In_nth_error tx_rows spec Tin)as(j & Nj).
assert(Ne:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact Logic.I. intros ->;cbn[List.In]in Side,I;lia. }
exact(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret spec j r hp
Group Member Nj Ne Slot ltac:(now rewrite Off) (proj1 Ready) M T K V Run b len x Seg In).
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & prevKey & val & Cell & K0 & V0 & off & I & Dom & Link).
exists tab,prevKey,val;rewrite !Record by lia.
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Link|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QbOa.

Module QaMd.
Import Qbh.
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
Import QbN QY QHG QFE QZ QaE QoG QiL QGr QIk QN Qam Qar QaJ Qad QaS Qdp.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import QCo Qbk QaQ Qq7 QIe.

Import QaBX QaGY Qa2 QaD Qbe QGB QTx QoJ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QatD QbN9 Qke Qa9J QQ Qaf Qaa QU QaG Qbw.

Import QaGZ QbOa Qa2X QbI QkB QarL Qdh QaIa Qads QaX QIA Qa3.

Definition mark_query (s:S)(side:option bool)row dst key (owns:word 64->N->Prop):=
match side with
| None => True
| Some block => (block=true ->row=account_index_table) /\
(query_tx_key s dst key \/ (w2n key+record_key_size row<=dimword 64 /\
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a)))
end.
Theorem mark_fee_links (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->

owns bs 80 ->owns fence(w2n first-w2n fence) ->mark_query s in_block row dst key owns ->
owns tx 72 ->owns log journal_bytes ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Group Member Side Slot M ArgD Key Val Run BsOwn FenceOwn Query TxOwn Log (Links & J) St.
destruct(mark_keeps_rollback s t bs tx msg fence first owns log in_block row dst key value ret
Group Member Side Slot M ArgD Key Val Run TxOwn Log J St)as(Jt & Stt).
refine(conj(conj _ Jt)Stt).
destruct in_block as[block|].
{ destruct Query as(Only & Q).
destruct block;[exact(payment_runtime_set_by s t bs tx msg fence first owns true row dst key value ret
Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)|
exact(payment_runtime_set_by s t bs tx msg fence first owns false row dst key value ret
Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)]. }
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns None row dst key value ret Group Member Slot M ArgD Key Val Run))as W.
destruct Group as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(row_binding_member s msg _ _ row Warm Member)as(pre & r & post & WarmEq & ((_ & Dptr) & _)).
cbn[mark_holder]in Slot;rewrite Slot in Dptr;injection Dptr as ->.
assert(Iw:List.In r warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a [B|[T|[Msg|(q & b & len & Iq & Seg & Cell)]]].
- exact(W bs 80 a BsOwn B).
- exact(W tx 72 a TxOwn T).
- apply(W fence _ a FenceOwn);unfold contained_word in *;clear -MF Fst Msg;lia.
- assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:table_address r<>table_address q)by(intro Bad;exact(nodup_app_distinct (old++fresh) warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(reusable_set_segment s t hp r key value ret (proj1(proj1 Gr r It)) H Max M ArgD Key Val Run b len a
Low Size End (proj1(apart_as_segments _ _)Peer b len Seg) Cell). }
destruct(setter_layout_globals s t hp ret M H A Max Run)as(Names & (top & Pt & At & Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(payment_cold_growth s t bs tx msg fence first hp top old fresh warm owns L Cold Pt (proj1 Grow)
_ _ Dom Byte Links);rewrite Names by(cbn;tauto);assumption.
Qed.
End QaMd.

Module Qbdx.
Import alignment.
Import QMm QaMd Qaeb QGB QCo QaPW QoG QbU Qb4 QbI Qfy.
Import QagJ Quc Qcm.
Import QaK Qbz Qns Qalo QakB QEy Qt8 Q7d Qzu QKE Qarh Qfa Qpl QxX QahV Qak1.
Import QLu.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qaq Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import extra.
Import Qcs QaJ Qar QaoA QaPW Qfd Qsk QbI QbU QaS Qa3 Qb8 Qbe QaD Qnm Qaj Qbv Qah.
Import Qak0 Qaka QaQj.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).




Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma mark_journal (s t:S) side row dst key value ret:
(forall b len,base b len ->owns b len) ->
List.In row(mark_schedule side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder side bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
mark_query s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q (Seed & Fee & St) Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret
(proj1(proj1(proj1 Seed))) Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.

Theorem code_mark_journal x z body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
mapped start ->reached QG.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z body ls rt r Sub Rec M At KeyAt En Eval Flow (proj1 Seed))as Post.
destruct Seed as(Seed & Saved);destruct KeyAt as(bs0 & Bs0 & Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments transaction_code) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
set(key:=block_key_address bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(account_setter_entry x transaction_code body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(mark_journal call z (Some false) (Build_record_table 40 52 56 8) dst key (n2w 1) v Sub
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(cbn;tauto) Slot Mx Dst Key Val Eval _ (conj Seed Saved) Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.


Theorem address_mark_journal x z field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->mapped x ->
(field=Qfd.transaction_reads \/field=block_reads) ->
(exists key,has_word x(strlit "addr")key /\owned_query 20 owns key) ->
QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow (Seed & Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key & Named & Query).
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & First & End & Bs & Ts & _).
destruct(account_setter_entry x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(has_word x(strlit "addr")actual)in Actual;
unfold has_word in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(mark_journal call z (Some false) (Build_record_table 8 20 24 32) dst key (n2w 1) v Sub
ltac:(now left) ltac:(now left) Slot M D K V Eval _ (conj Seed Saved) Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
refine(mark_journal call z (Some true) account_index_table dst key (n2w 1) v Sub
ltac:(apply in_or_app;right;now left) I Slot M D K V Eval _ (conj Seed Saved) Post).
split;[reflexivity|now right].
Qed.
End Storage.
End Qbdx.

Module Qbt7.
Import Qaeb QMb QoG QiL.
Import Qbdx.
Import QagJ Quc Qcm.
Import QaK Qbz Qns Qalo QakB QEy Qt8 Q7d Qzu QKE Qarh Qfa Qpl QxX QahV Qak1.
Import QLu.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qaq Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import extra.
Import Qcs QaJ Qar QaoA QaPW Qfd Qsk QbI QbU QaS Qa3 Qb8 Qbe QaD Qnm Qaj Qbv Qah.
Import Qak0 Qaka QaQj.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).



Theorem warm_phase_journal (en u z:S) q args p ls rt o lower:
mapped en ->frame_record ev ->dispatch_phase msg addresses ev en owns q (strlit "warm_address") u ->
(forall b len,base b len ->owns b len) ->
dispatch_data_writer (strlit "warm_address")=true ->calls_here q (strlit "warm_address") args ->
reached dispatch_body en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->finish_or_error o ->
lower<=clock z ->active_child call ev ->P call ->
active_child en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_ & Outer)|(key & top & mid & Eq & Mark & Path & At & Name & Al & Size & Copied)].
{ exfalso;exact(outer_dispatch_cold q _ args W Outer Here eq_refl). }
unfold dispatch_buffer_site in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(delegated_read_shape q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(copied_warm_shape q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(copied_warm_preserves mid u z q key ev p ls rt o lower P (fun _=>False)
(proj1(path_mapped _ _ _ _ M Path)) Name At Warm Enter Ac Run Flow Time Seed _ (path_mapped _ _ _ _ M V) _)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms
(f_equal (@globals _ _) Same) (f_equal (@memaddrs _ _)Same) (f_equal (@be _ _)Same)
(fun a _ _=>f_equal (fun m=>m a)(f_equal (@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:ordinary_warm_target s msg dst).
{ assert(EvMid:active_child mid ev).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev Path));exact Active. }
exact(copied_warm_target_before_set mid u s q ev msg dst (proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _ (path_mapped _ _ _ _ M V) Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t None (Build_record_table 152 20 24 4) dst key (n2w 1) ret Sub ltac:(now left) I (proj1 Target) Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec Ms T K Val Exec (proj1 Old) Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(allocated_message_query key top addresses Al Size)].
Qed.
End Storage.
End Qbt7.

Module Qa01.
Import Qaeb QMb QoG QiL QaE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu Qa4 Qay Qaap Qacs Q5t QjC Qqr Qnb Qat QJ QQ QeR QaQ QgP Qfe Qam QkK QdI Qep Qae Qad Qbj Qa2 QZ QU QbK Qab Qak QN QT QHA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qns Q4K Qbl Qag Qac QHC Qan QaY QaW Qah ProtectedGlobal Qab4 Qrn QaO QeM Q5V Qao.
Import Qb7 QbC Qfd Qsk.

Import QKg Q79 Qu8 Qapm Q54 Qam2 QG Qaq QY QZ Qbg QdM Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_journal_sites (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem account_journal_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
calls_here site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached QG.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial (Witness & Calls).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t
Rec Region Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold dispatch_data_writer in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(checked_callee_tree x z f args body ls rt r P lower account_atom account_leaf 5 M _ _ _ Non
(account_writer_checked f W NC NB) Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply account_witness_site_exact in A;subst a;exact(Witness u o t At Run Out Time Prior).
+ destruct(dispatch_set_site_exact a A)as[tab ->].
destruct(dispatch_set_exit tab u t o (proj1(path_mapped _ _ _ _ (M:mapped call) At)) Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
refine(Same fin (set_locals(locals u)fin) (mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl _).
exact(Calls (dispatch_set_call tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl))) ltac:(discriminate) At (conj eq_refl eq_refl) En SetRun I Time
(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t (or_introl Good) Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root (entry_reached body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
destruct(quiet_call_finishes_as_return u t (strlit "acct_empty") xs p loc sh o (proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(empty_account_floor (w2n h)sub t _ Mu (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run I)as(top & Top & Grow).
destruct(empty_account_alignment sub t _ Mu (ex_intro _ h(conj Ptr Al)) Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(full_globals_sound name _ (preserves_key_sound name 5) (function_body guestFn_acct_empty) (Check name K) sub t _ (proj1 Mu) Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns (proj1 Gr) Region Ptr Top
(proj1 Grow) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) LogBefore _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_count sub t _ (proj1 Mu) Run). }
split.
+ exact(registered_scan_handler_field sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_ws sub t _ (proj1 Mu) Run).
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub t bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(empty_account_high input ctxt s0 k sub t (ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End Qa01.

Module QSS.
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
Import QbN QY QHG QFE QZ QaE QoG QiL QGr QIk QN Qam Qar QaJ Qad QaS Qdp.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import QCo Qbk QaQ Qq7 QIe.

Import QaBX QaGY Qa2 QaD Qbe QGB QTx QoJ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_scratch (e site:S)bs tx log msg fence first hp top owns key low:
low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->
owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->untouched_storage e tx fence ->
fee_links tx log site /\untouched_storage site tx fence.
Proof.
intros Start BS Size Owned Prefix Group H Last Grow Bs Ts D B Keep Below Key (Links & OldJournal) St.
pose proof Group as(h & _ & fresh & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory site a=memory e a)
by(intros a L Fit;apply Keep;lia).
split.
2:{ refine(untouched_by_frame e site tx fence St _ D (eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold gas_cell;apply Low;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(payment_links_window e site bs tx msg fence first hp top owns key 64 low
Group H Last Grow ltac:(right;split;lia) (or_introl Owned) Bs Ts D B Start (or_intror Prefix) Keep Links).

- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & Width & Upper).
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(row_binding_member e tx _ _ spec Tr Tin)as(xs & q & ys & _ & (Dom & _) & _).
assert(Slot:leaf_table_slot e tx(record_offset spec)(table_address r))by(split;[exact Dom|now rewrite Off]).
pose proof(runtime_tx_row_owned e bs tx msg fence first owns hp spec r Group H Tin Slot (proj1 T)
key 64 b len Owned Seg)as Away.
pose proof(runtime_tx_row_owned e bs tx msg fence first owns hp spec r Group H Tin Slot (proj1 T)
(n2w 88) (w2n bs+80-88) b len Prefix Seg)as LowGap.
unfold segment_apart in LowGap;change(w2n(n2w 88:word 64))with 88 in LowGap.
unfold contained_word in In;unfold segment_apart in Away;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & k & val & Cell & K & V & off & I & Dom & Slot).
exists tab,k,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QSS.

Module QbZr.
Import Qaeb QSS QoG QiL Qa01 QaCd Qnq Qe4 Qfy.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QaS Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qaq Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(block_key_address bs).
Hypothesis KeyLog:w2n(block_key_address bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Definition journal_read_sites lower (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call (dispatch_set_call tab) u ->
calls_here (dispatch_set_call tab) (strlit "htab_set") xs ->
QJ.entry_call u (strlit "htab_set") xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem storage_journal_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
journal_read_sites lower body call ->
account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx (Read & SetRow).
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
(reached_trans _ _ _ _ _ _ At Visit))as(bs0 & Name & Key).
destruct Seed as(Seed & Fee & St).
pose proof(proj1(proj1(proj1 Seed)))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args p ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range en z (block_key_address bs) v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:heap_ptr_at z h)by(unfold heap_ptr_at;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns (block_key_address bs) 0 (N.le_0_l _) BSKey KeyLog
_ _ (proj1(proj1(proj1 Seed))) Ptr Top (N.le_refl _) ltac:(now rewrite G) ltac:(now rewrite G)
Dom B _ LogBefore ltac:(now rewrite G) Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply message_prefix_region.
- intros;apply W;lia.
Qed.
End Storage.
End QbZr.

Module QbZs.
Import Qaeb QSS QoG QiL Qa01 QaCd Qnq Qe4 Qfy.
Import QeO Qag Qkn Qd7.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaBb QaY Qwo QbS Qav Q8n QRM QMT QgP Qdw QT QG QQ QJ Qaf Qab Qad QfO Qam Qas Qaw Qbn.
Open Scope N_scope.

Import SourceSemantics.
Import Q2q Qacz Qb7 Qai QdJ Qap QaQ Qfs Qcc Qe4 Qfk Qaa Qan QbC QU Qae QbN.
Import panProps.

Import QadI Qak Qhq.
Import finite_map.
Import string.
Import mlstring.
Import Qbd QxB Q2P QcT QoJ Qcz Qbk.
Import panLang.
Import Qjv QKg Q4K QHC QeR Qbt.
Import QafL QPY QLk Qar QaX.
Local Opaque evaluate guest_table guestAst.

Import Q1n QPY Q1H Qapn.

Import Qu8 Qwn Qazm Qakw QdI QaWp Qa6 Qfa Qabd Q4r Qet Qd2 Qaq Qae Q0s QafL QZ QdJ.
Section Witness.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(block_key_address bs).
Hypothesis KeyLog:w2n(block_key_address bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Theorem witness_journal input ctxt s0 k lower after depth en (s t:S) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached QG.entry_call start process_child_tail after ->opened_child_layout after ev ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
reached depth_prepare depth dispatch_body en ->reached dispatch_body en after_block_read s ->
(forall b len,base b len ->owns b len) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(after_block_read,s)=(r,t) ->launch_flow r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root (Rec & _ & rec0 & Cur & Ahead) At Same Entry Visit Sub BA AF AB BT Run Flow Cut
(((Gr & Ix) & (Cold & Cache) & (Q & Link & Src & Dst)) & Fee & St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=guest_table)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(path_code _ _ C _ _ Hit)as Code.
destruct(witness_flow_return s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & _).
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & Early).
assert(Order:input_nibble_order (set_clock k s0) w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read s w D Origin
(reached_trans _ _ _ _ _ _ At Rel) Order)as(nib & Bound & Gap).
pose proof Live0 as(h0 & H & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
pose proof(account_witness_registered_owned input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns
Prefix D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Top & Al & Lim & _ & _ & _ & _ & _ & BsT & TsT & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(witness_word_kept s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(returning_marked_heap_floor after_block_read s t (w2n h) v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Top;rewrite Top in Hn;injection Hn as <-.
assert(Check:List.forallb(Qah.entry_ok journal_key ws_member)(functions guestAst)=true /\
keeps_key journal_key ws_member after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns (block_key_address bs) (w2n w)
Le BSKey KeyLog _ Prefix (proj1 Gr) Ptr Top (proj1 Grow)
(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) Dom Byte (fun a Lw Hi _=>Keep a Lw Hi) LogBefore
(run_keeps_key _ _ (proj1 Check)(after_block_read,s) Code (proj2 Check) _ _ Run) Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(account_witness_index_separation input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v
D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa _ ltac:(lia) BT Ix Run Cut).
exact(conj(runtime_table_restriction s bs tx msg fence first owns _ Sub (proj1 Gr))(proj2 Gr)).
- split.
+ destruct(returning_marked_heap_floor after_block_read s t (w2n h) v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Top;rewrite Top in Hn;injection Hn as <-.
exact(proj2(packet_interval (set_clock k s0) s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w
Ptr Top Al Grow Dom Byte (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (after_block_read,s) Code eq_refl _ _ Run)
Name Keep (proj1 Gr) Cold Cache)).
+ split.
* destruct(regular_rows_older s t bs tx msg fence first owns h (proj1 Gr) Prefix Ptr Q Dom Byte (eq_trans TsT(eq_sym Ts))
(fun a Low High=>Keep a ltac:(lia) High))as(Storage & Rows).
exact(conj Storage(ex_intro _ top(conj Top(account_row_at_heap t bs tx msg fence first owns h top (proj1 Grt) Top Rows)))).
* destruct(reached_depth_record_order _ depth C To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(depth_witness_order depth s _ (path_code _ _ C _ _ To)Order0 Rel)as(fp & sp & Fp & Sp & Range).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite frame_slot_offset by lia;reflexivity).
split.
-- exact(eq_trans(witness_high_cell input ctxt s0 k en s t v nib (ev+n2w 112)%w h sp lower D Dispatch Visit
ltac:(lia) Ptr Max Sp ltac:(lia) U Pa Cut Bound ltac:(lia) Run) Link).
-- assert(Eq:forall i,i<=168 ->gas_cell t msg i=gas_cell s msg i).
{ intros;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End QbZs.

Module QaSU.
Import Q38 Qaeb Qbt6 QboE Qbt7 Qa01 Qbdx QbZr QbZs QaE.
Import QEX Qpl.
Import Qt8 QEy.
Import QLu QxX.
Import Qxf QMm Qfd QcT.
Import QaHf Qsk.
Import QaCd Qaw Qas Qaz.
Import QIg.
Import QNe QtW Qet QhK Qav Qdx QZ.
Import QdM.
Import QKE Qns QmU Qtt Qcm Qao Qah.
Import Qan.
Import Qu8 QkK QdI Qep Qk9 QJ Qbt Qca Qh7.
Import Qsd Qfa.
Import QJo Qnq.
Import Qwn.
Import QnX.
Import QaAT Qd5.

Import Qcn Qhu QLW Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qit QY QT Qca QaW QiQ QU Qps Qav Qbn Qbg QgZ QaK Qak Qep QQ QaR Qd2 Qet Qrq Qab Qai Qbz Qh7 Qvg QgK QyN QJR QfA QJ QaY Qac Qag QLc QuS Qq7 QCw Qdw Qhg QBS QkK QdI QgP Qdx QeO Qaa QaQ QGl QN QG Qdd Qad Qbk Qbs Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QF0 QFO QpM Qli.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QNs QPm Qa4 Qex QM9 Qam Qaq.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet) msg fence first owns /\index_message_separation s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,add_interval
(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len).

Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal (after:S) frame:=
forall depth,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,calls_here site (strlit "set_delegation") args ->
reached depth_prepare depth site x ->QJ.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->J frame call ->J frame y.

Theorem journal_helpers input ctxt s0 k (after depth:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start process_child_tail after ->
wrapper_packet_origin start lower process_child_tail after msg packet ->Covered ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->active_child after frame ->mapped depth ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->

w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owns fence(w2n first-w2n fence) ->
(forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w) ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
delegation_journal after frame ->
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) ->
forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare depth site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq BSKey KeyLog LogBefore Region Order (_ & Plain) Auth NZ.
pose proof(proj1 Layout)as Rec.
assert(Ev:active_child depth frame)by(unfold active_child;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 M);
apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:active_child call frame).
{ unfold active_child;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare depth site x (proj1 M)depth_keeps_active Visit));exact Ev. }
unfold depth_helper in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- exact(Auth depth At Eq NZ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
pose proof(entry_reached depth_prepare depth site x _ args dispatch_body ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur (proj1 Data0))as(Recipient & Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
LogBefore call y o (path_mapped _ _ _ _ M Entry) Cur Rec Cells Data0 Region Eval Good Cut
(fun gate Re I=>Warm gate Re (proj1 I)) _).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> & _)|(k0 & t0 & m0 & -> & _)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,add_interval (message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->R b len)
by(intros b len O;exact(Inc b len (Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+ exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r (path_mapped _ _ _ _ M Entry) (Order call Entry) RegionR V H E Run Valid Init).
+ pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(entry_reached depth_prepare depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf) Writer NotCopy Other H E Run Valid Bound
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Sub)) Rec RegionR Init
(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower process_child_tail after p sub Decls Begin Origin (reached_trans _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub) Rec CoverR Early TxEnd
(conj _ _))).
* intros d res last Inside Exec Flow0 Budget Start.
pose proof(entry_reached dispatch_body call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(reached_trans _ _ _ _ _ _ FromCall Inside) CoverR BA AF AB BT Exec Flow0 Budget Start).
* intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_ <-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA (or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec (proj1(proj2(proj2(proj2(proj1 Data0))))) Recipient Phase CoverR Writer Other H V E Inside (or_intror eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last Qfd.transaction_reads fn setloc out result CoverR Rec MapA (or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qfd.transaction_reads
Mc Cur Rec (proj1(proj2(proj2(proj2(proj1 Data0))))) Recipient Phase CoverR Writer Other H V E Inside (or_introl eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(declaration_domain guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0 (reached_trans _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(dispatch_warm_set_caller u a name xs p loc sh (proj1(path_mapped _ _ _ _ M Leaf)) Writer E Inside).
Qed.

End Tail.
End QaSU.

Module QaI5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QmU QY QT Qah Qca QiQ QU Qk9 Qtt QdM Qbn Qcm QZ Qaq Qbg QgZ QaK Qep Qa4 QQ QaR Qd2 Qet Qrq QZZ Qt8 Qab Qbz Qh7 Qvg QfA Qan QJ QaY Qbt Qag QkK QdI QgP QeO Qaa QaQ QN QG Qdd Qad Qbs QxX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QaVF Qam2 Q54 Qwn Qli QpM QnX Qae.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qu8 QVw QVX QFF Qoj QkW Qax.
Local Example delegation_ws:keeps_key(strlit "ws")outside_state_init deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Theorem authorization_cache_at_loop (call head:S) written:
mapped call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
reached deleg_body call authorizations_loop head ->
heap_ptr_at call written ->written_frame call head written ->Data call ->
(registered_scan_tables head bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\
index_message_separation head msg) ->Data head.
Proof.
intros M Rec Region Path H (Names & Dom & Byte & (hp & h & P & Q & Le) & Keep)
((Gr & Ix) & (Cold & Cache) & Fields) Scan.
pose proof(proj1(proj1 Scan))as(top & os & fs & wm & Ptr & A & Max & _).
unfold heap_ptr_at in H,P,Q;rewrite H in P;injection P as <-.
unfold heap_ptr_at in Ptr;rewrite Ptr in Q;injection Q as <-.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 M) delegation_ws Path))as World.
split;[exact Scan|];split.
- refine(packet_cache_message_write start call head written top bs pl rows n bo arr tx log buf msg fence first packet 48
H Ptr A (conj Le Max) ltac:(lia) ltac:(lia) ltac:(lia) World _ Dom Byte _ Cold Cache).
+ intros k [-> | ->];apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
- refine(transfer_fields_message_write call head bs tx msg fence first addresses written top 48 ev owns (proj1 Gr) Region
H Ptr Le ltac:(lia) ltac:(lia) ltac:(lia) Dom Byte _ _ _ Fields).
+ apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
+ unfold gas_cell;apply Keep;right.
destruct Rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite frame_slot_offset by lia;change(scratchStart<=w2n ev+112);lia.
Qed.
End Depth.
End QaI5.

Module QaKj.
Import Qam.
Import Qag Qaq Quc.
Import Qaw Qas QfO Qet QaQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfd QEX Qapv Qh4 Qb7 QY Qah Qca Qak1 QagJ Q6T Qk9 Qabd QanE QPD Qpl Qns QaeV Q7d QEy Quc Qtt Qav QdM Qbn Qcm Qap Qbg QaK Qak QaO Qep QalH Qa4 QQ Qd2 QKg Qap3 QakB Qaka Qak0 Qzu QKh Qalo Qt8 Q2q Qxf Qab Qai Qbz Qfa Qjg QapO Qan QJ QaY Qapu QkK QdI QgP QeO Qaa QN QG Qaz Qao QdJ QxX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws
after depth call frame msg tx log buf dir floor fence first packet stop w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let owns:=add_interval(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\len=receipt_region_size bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bo<=w2n arr ->w2n pl+64<=w2n bs ->
w2n(block_key_address bs)+52<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached QG.entry_call start process_child_tail after ->
opened_child_layout after frame ->reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->reached depth_prepare depth dispatch_body call ->
active_child call frame ->gas_cell call frame 112=Word msg ->ordinary_recipient_cells call msg bs ->
gas_cell call frame 168=Word w ->ordinary_warm_target call msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
lower<=clock(snd(evaluate(dispatch_body,call))) ->scan call ->
(forall q name xs u p loc sh r z,
dispatch_data_writer name=true ->name<>strlit "memcpy" ->dispatch_outer_site q name=true ->
calls_here q name xs ->reached dispatch_body call q u ->QJ.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->finish_or_error r ->active_child sub frame ->
scan sub ->scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory sub a) /\
forall gate,reached dispatch_body call dispatch_alloc gate ->dispatch_warm_header gate frame msg.
Proof.
intros D start owns scan U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound Pl Bo
Origin Root Layout To Eq Entry Active L AtCall HandleCall (FieldCall & HeadCall) MsgBeforeTab TabBound Time Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ To Entry))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Mc);apply(scalar_frame_access call frame _ Mc (proj1 Layout));[lia|reflexivity|lia|reflexivity]).
assert(Ext:w2n msg+176<=scratchStart)by lia.
assert(PreCalls:forall q name xs u p loc sh r z,
dispatch_data_writer name=true ->name<>strlit "memcpy" ->dispatch_outer_site q name=true ->
calls_here q name xs ->reached dispatch_body call q u ->QJ.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->finish_or_error r ->active_child sub frame ->
scan sub ->scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory sub a).
{ intros q name xs u p loc sh r z W NoCopy Outer H V En sub Ex Out Ac Reg.
pose proof(entry_reached dispatch_body call q u name xs p loc sh V H En)as Reach.
fold sub in Reach;pose proof(reached_return_time _ _ _ _ Reach)as Clock;rewrite Ex in Clock;cbn[snd]in Clock.
destruct(decide(name=strlit "compute_jumpdests"))as[->|OtherName].
{ pose proof(reached_trans _ _ _ _ _ _ Global V)as Seen.
assert(TimeU:lower<=clock u).
{ pose proof(evaluate_clock _ _ _ _ Ex);unfold sub in *;cbn[set_locals dec_clock set_clock clock]in *;lia. }
pose proof(initialized_bitmap_arenas start u q xs lower M (declaration_base _ _ _ D) U P H Seen TimeU)as Arena.
exact(bitmap_registered_scan u z xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen) Arena En Ex Out Reg (or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) Pl Bo). }
pose proof(reached_trans _ _ _ _ _ _ Global V)as Seen.
pose proof(entry_reached q u q u name xs p loc sh (reached_root _ _) H En)as Called.
refine(dispatch_account_scan u z lower q name xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen) W NoCopy OtherName H En Ex Out ltac:(lia) Reg
(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) Pl Bo _ _).
{ intros witness_state o1 t AtW Rw Fw Tw Gw.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ V(reached_trans _ _ _ _ _ _ Called AtW))))as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read witness_state pl D Origin Rel NibOrder)as(nib & Nw & Bound).
destruct(proj1(proj1 Gw))as(hp & os & fs & ws0 & Ptr & Al & Max & BsRoom & TxRoom & FenceRoom & MsgRoom & FirstRoom & _).
pose proof(block_key_above_record bs ltac:(lia))as KeyStart.
exact(ordinary_witness_scan input ctxt s0 k witness_state t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o1 D
(reached_trans _ _ _ _ _ _ Root Rel) Nw Bound Sponge PlBs ltac:(lia) BoArr FloorBound ltac:(lia) BufEnd Pl Bo U P Rw Fw Tw Gw). }
intros inner g argv a b0 locals0 sh0 o0 t0 Leaf NonEmpty It Hc Ec callee R Good Budget Gr.
pose proof(reached_trans _ _ _ _ _ _ Called It)as FromCall.
pose proof(reached_trans _ _ _ _ _ _ V FromCall)as Nested.
pose proof(entry_reached dispatch_body call inner a g argv b0 locals0 sh0 Nested Hc Ec)as Re.
destruct(decide(g=strlit "sk_make"))as[->|NonKey].
{ pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry Nested))as After.
exact(ordinary_storage_key_scan a t0 argv b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root After))
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet inner a D Origin After)
PlBs KeyBo KeyArr ltac:(lia) Ec R Good Gr). }
destruct Leaf as[Leaf|(FnSet & SetSite)].
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0 & Member & Eq0);apply bool_decide_spec in Eq0;subst g0.
cbn[map List.In]in Member;intuition congruence. }
destruct SetSite as[tab Shape].
destruct(decide(tab=transaction_code))as[->|OtherTable].
{ subst inner g;destruct Hc as[_ <-].
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry Nested))as After.
exact(ordinary_dispatch_code_set start a t0 b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M
(reached_trans _ _ _ _ _ _ Root After)
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet _ a D Origin After) Ec R Good Gr). }
assert(ColdOrWarm:((tab=Qfd.transaction_reads \/tab=block_reads) /\dispatch_low_address a bs) \/
tab=warm_addresses \/~dispatch_low_address a bs).
{ destruct(classic(dispatch_low_address a bs))as[Low|Away];[destruct tab;intuition congruence|auto]. }
destruct ColdOrWarm as[(ReadTable & Low)|Rest].
{ subst inner g;destruct Hc as[_ <-].
exact(ordinary_dispatch_address_set a t0 tab b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Global Nested)) ReadTable Low Ec R Good Gr). }
exfalso;assert(NoWarm:tab<>warm_addresses).
{ intros ->;subst inner;apply(outer_dispatch_cold q name xs W Outer H).
exact(dispatch_warm_set_caller u a name xs p loc sh (proj1(path_mapped _ _ _ _ Mc V)) W En It). }
destruct Rest as[Warm|Away];[contradiction|].
assert(ReadTable:tab=Qfd.transaction_reads \/tab=block_reads)by(destruct tab;intuition congruence).
assert(Primary:recipient_call_mark q=true).
{ pose proof(ordinary_creation_read_excluded call u frame msg bs q name xs (proj1 Mc) Active
(scalar_frame_access call frame 112 Mc (proj1 Layout) ltac:(lia) eq_refl) L AtCall V H)as Cold.
change(plain_dispatch_read q=false)in Cold;unfold dispatch_outer_site in Outer;rewrite W,Cold in Outer.
destruct(bool_decide(name=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
destruct(recipient_call_mark q);auto;discriminate. }
apply Away;subst inner;exact(primary_dispatch_read_key call u a frame msg bs q name xs p loc sh _ (proj1 Mc) Active
(scalar_frame_access call frame 112 Mc (proj1 Layout) ltac:(lia) eq_refl) L AtCall V H Primary En It ReadTable).
}
split;[exact PreCalls|].
intros gate AtGate.
assert(Dom:memaddrs call(frame+n2w 112)%w)by exact(scalar_frame_access call frame 112 Mc (proj1 Layout) ltac:(lia) eq_refl).
assert(Keep:forall a,warm_header_address frame msg w a ->memory gate a=memory call a).
{ refine(proj2(allocation_scan_prefix call gate frame msg w bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) fence first owns Mc Active (proj1 Layout) Cells Ext ltac:(lia) _ Live _ AtGate)).
- left;left;right;auto.
- intros qs fn argv Query HereQ us b1 l1 sh1 o1 t1 Seen (Gr & Words) Equery RunQ FlowQ.
unfold allocation_query_site in Query;apply orb_true_iff in Query as[Creation|Primary].
{ pose proof(ordinary_creation_read_excluded call us frame msg bs qs fn argv (proj1 Mc) Active Dom L AtCall Seen HereQ)as Bad;congruence. }
destruct(dispatch_recipient_call_key call us frame msg bs qs fn argv (proj1 Mc) Active Dom L AtCall Seen HereQ Primary)as(ptr & NamedQ & LoQ & HiQ).
pose proof(path_mapped _ _ _ _ Mc Seen)as Mu.
pose proof(entry_reached dispatch_body call qs us fn argv b1 l1 sh1 Seen HereQ Equery)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as ClockQ;rewrite RunQ in ClockQ;cbn[snd]in ClockQ.
assert(AcQ:active_child (set_locals l1(dec_clock us))frame).
{ unfold active_child;change(FLOOKUP(globals us)(strlit "ev")=Some(ValWord frame));rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mc) dispatch_keeps_ev Seen));exact Active. }
assert(SQ:scan(set_locals l1(dec_clock us))).
{ exact(registered_scan_same_data us (set_locals l1(dec_clock us)) bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns Mu eq_refl eq_refl eq_refl eq_refl
ltac:(left;left;right;auto) Gr). }
destruct(recipient_writer_site qs fn argv Primary HereQ)as(WQ & NoCopyQ & OuterQ).
split;[exact(proj1(PreCalls qs fn argv us b1 l1 sh1 o1 t1 WQ NoCopyQ OuterQ HereQ Seen Equery RunQ FlowQ AcQ SQ))|].
destruct(recipient_call_shape qs fn argv Primary HereQ)as(NameQ & ->).
destruct(passed_read_key us fn b1 l1 sh1 ptr (strlit "recipient")(proj1 Mu)NamedQ NameQ Equery)as(_ & KeyQ).
assert(SlotQ:gas_cell (set_locals l1(dec_clock us))msg 152=Word w).
{ unfold gas_cell;change(memory us (msg+n2w 152)%w=Word w);rewrite Words by(right;now left).
exact FieldCall. }
destruct(proj1(proj1 SQ))as(hq & osq & fsq & wsq & _ & _ & MaxQ & BsEnd & TxEnd & FenceEnd & MsgEnd & QEnd & _).
pose proof(block_key_above_record bs ltac:(lia))as KeyStart.
assert(Frames:forall a,warm_header_address frame msg w a ->memory t1 a=memory us a).
{ refine(primary_query_headers input ctxt s0 k us t1 lower qs fn _ b1 l1 sh1 o1 frame w bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first ptr D M
(reached_trans _ _ _ _ _ _ Global Inside) Mu Primary HereQ Equery KeyQ LoQ HiQ
(proj1 Layout) SlotQ ltac:(lia) Ext Sponge PlBs ltac:(lia) BoArr FloorBound ltac:(lia) BufEnd
Pl Bo KeyBo KeyArr ltac:(lia) U P _ _ _ RunQ FlowQ ltac:(lia) SQ).
- intros inner0 u1 Rel;exact(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet inner0 u1 D Origin
(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel)))).
- intros u1 Rel;exact(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read u1 pl D Origin
(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel))) NibOrder).
- intros u1 o2 t2 Rel _ _ _;exact(ordinary_witness_scratch_cap start after depth u1 frame (proj1 M)
(reached_trans _ _ _ _ _ _ Root To) Eq Layout (reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel))). }
intros a Member;exact(eq_trans(Frames a Member)(Words a Member)). }
exists w;unfold ordinary_warm_target,gas_cell in *;split;[|split];
rewrite Keep by(unfold warm_header_address;auto);assumption.
Qed.

Lemma gate_ownership {F}(s:state 64 F) bs tx msg fence first owns
(base:word 64->N->Prop) (bo arr packet stop:word 64):
runtime_tables_owning s bs tx msg fence first owns ->
(forall b len,base b len ->owns b len) ->
owns (block_key_address bs)(receipt_region_size (block_key_address bs) arr) ->
owns packet(w2n stop-w2n packet) ->
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr ->
runtime_tables_owning s bs tx msg fence first
(add_interval(fun b len=>base b len \/ (b=bo /\len=receipt_region_size bo arr)) packet stop).
Proof.
intros(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & Bl & Tr & Wa & (Gr & Distinct) & ND & Bounds)
Sub Big Pack Low High.
exists hp,os,fs,wm;do 13(split;[assumption|]);split;[split;[|exact Distinct]|split;[exact ND|]].
- intros r Ir;destruct(Gr r Ir)as(Ready & Avoid);split;[exact Ready|].
intros b len c l [[Base | (-> & ->)]|(-> & ->)] Seg.
+ exact(Avoid _ _ _ _ (Sub _ _ Base) Seg).
+ destruct(Avoid _ _ _ _ Big Seg);unfold receipt_region_size,segment_apart in *;[left|right];lia.
+ exact(Avoid _ _ _ _ Pack Seg).
- intros b len [[Base | (-> & ->)]|(-> & ->)].
+ exact(Bounds _ _ (Sub _ _ Base)).
+ pose proof(Bounds _ _ Big);unfold receipt_region_size in *;lia.
+ exact(Bounds _ _ Pack).
Qed.
End QaKj.

Module QaxV.
Import QdJ Qap.
Import QaKj QfO QaQ QaO Qai QgP QKh.
Import QEX Qpl.
Import QPD QiQ Q6T Q38 Qbg.
Import Qt8 QEy.
Import QLu QxX.
Import Qxf QMm Qfd QcT.
Import QaHf Qsk.
Import QaCd Qaw Qas Qaz.
Import QIg.
Import QNe QtW Qet QhK Qav Qdx QZ.
Import QdM.
Import QKE Qns QmU Qtt Qcm Qao Qah.
Import Qan.
Import Qu8 QkK QdI Qep Qk9 QJ Qbt Qca Qh7.
Import Qsd Qfa.
Import QJo Qnq.
Import Qwn.
Import QnX.
Import QaAT Qd5.

Import Qcn Qhu QLW Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qit QY QT Qca QaW QiQ QU Qps Qav Qbn Qbg QgZ QaK Qak Qep QQ QaR Qd2 Qet Qrq Qab Qai Qbz Qh7 Qvg QgK QyN QJR QfA QJ QaY Qac Qag QLc QuS Qq7 QCw Qdw Qhg QBS QkK QdI QgP Qdx QeO Qaa QaQ QGl QN QG Qdd Qad Qbk Qbs Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QF0 QFO QpM Qli.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QNs QPm Qa4 Qex QM9 Qam Qaq.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).

Definition initial_dispatch_sites (after:S) (frame:word 64):=
(forall depth,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
~(exists te,gas_cell depth msg 8=Word te /\gas_cell depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,calls_here site (strlit "set_delegation") args ->
reached depth_prepare depth site x ->QJ.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->Data frame call ->
Data frame y /\forall w,gas_cell after frame 168=Word w ->ordinary_warm_target after msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
forall a,authorization_header_address frame msg w a ->memory y a=memory x a).

Theorem initialized_dispatch_sites input ctxt s0 k (after last:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(block_key_address bs)+52<=w2n bo ->
w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached QG.entry_call start process_child_tail after ->opened_child_layout after frame ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns (block_key_address bs)(receipt_region_size (block_key_address bs) arr) ->
owns packet(w2n stop-w2n packet) ->
mapped after ->frame_record frame ->gas_cell after frame 112=Word msg ->
message_warm_handle after frame msg ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->w2n stop<=scratchStart ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
owns fence(w2n first-w2n fence) ->Data frame after ->
initial_dispatch_sites after frame ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link (w & Ev & Slot & Handle) Recipient (w' & Target & Floor & Msg & Bound)
Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as <-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:active_child depth frame)by(unfold active_child;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);
apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:gas_cell depth frame 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Facts:ordinary_recipient_cells en msg bs /\gas_cell en frame 168=Word w /\ordinary_warm_target en msg w).
{ refine(dispatch_seed_from_delegation depth en frame msg bs w Md Cur Cells Rec DepthLink _
ltac:(unfold gas_cell;rewrite Mem;exact Slot) _ Floor ltac:(lia) _ Entry).
- destruct Recipient as(ptr & Low & High & Src & Dest);exists ptr;unfold gas_cell in *;rewrite Mem;auto.
- unfold ordinary_warm_target,gas_cell in *;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(delegation_entry_memory depth x q args (proj1 Md)Visit Here) Same)as Copy.
pose proof(entry_reached depth_prepare depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ To Inside)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,gas_cell depth msg 8=Word te /\gas_cell depth te 152=Word(n2w 0)).
{ intros(te & Env & Zero).
pose proof(empty_depth_no_delegation depth x frame msg te q (proj1 Md) Cur
(scalar_frame_access depth frame 112 Md Rec ltac:(lia) eq_refl) DepthLink Env Zero Visit)as Bad.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in *.
assert(Ac:active_child c frame)by(unfold active_child;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));
rewrite (f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
after c Rec Region M (f_equal snd Copy) (reached_domain _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit) _ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia) Ac Prior)
w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0 & Slot0 & Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables & Cat) & Sep).
pose proof Tables as(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & _).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia) BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite <-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia) ltac:(lia) Origin Root Layout To Same Entry Active
(proj1(proj2(proj2(proj2 Init)))) Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock)
(conj(conj Small Cat)Sep)) gate AtGate).
Qed.
End Tail.
End QaxV.

Module QaGF.
Import QbTA QMb Qaeb QaSU QiL QaE.
Import QaI5 QaxV QIm QFF QxD QVw QMa Qoj Qbw Qhx QbC Qc7 Qac.
Import QdJ Qap.
Import QaKj QfO QaQ QaO Qai QgP QKh.
Import QEX Qpl.
Import QPD QiQ Q6T Q38 Qbg.
Import Qt8 QEy.
Import QLu QxX.
Import Qxf QMm Qfd QcT.
Import QaHf Qsk.
Import QaCd Qaw Qas Qaz.
Import QIg.
Import QNe QtW Qet QhK Qav Qdx QZ.
Import QdM.
Import QKE Qns QmU Qtt Qcm Qao Qah.
Import Qan.
Import Qu8 QkK QdI Qep Qk9 QJ Qbt Qca Qh7.
Import Qsd Qfa.
Import QJo Qnq.
Import Qwn.
Import QnX.
Import QaAT Qd5.

Import Qcn Qhu QLW Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qit QY QT Qca QaW QiQ QU Qps Qav Qbn Qbg QgZ QaK Qak Qep QQ QaR Qd2 Qet Qrq Qab Qai Qbz Qh7 Qvg QgK QyN QJR QfA QJ QaY Qac Qag QLc QuS Qq7 QCw Qdw Qhg QBS QkK QdI QgP Qdx QeO Qaa QaQ QGl QN QG Qdd Qad Qbk Qbs Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QF0 QFO QpM Qli.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QNs QPm Qa4 Qex QM9 Qam Qaq.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition journal_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last.

Theorem delegation_from_journal_loop (after:S) frame:
mapped start ->reached QG.entry_call start process_child_tail after ->
frame_record frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->message_warm_handle after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n log+journal_bytes<=w2n tx ->
journal_authorization_loop after frame ->
delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient (tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active (Live & Fee & Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) To)as Md.
pose proof(eq_trans(delegation_entry_memory depth x site args (proj1 Md)Visit Here) Eq)as Copy.
assert(Same:memory_globals call=memory_globals after)by exact Copy.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof(entry_reached depth_prepare depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ Md Visit)) Fn Look)as Shape;subst body.
assert(Rd:eval call authorization_msg=Some(ValWord msg)).
{ apply(frame_slot_read call frame 112 msg Active (scalar_frame_access call frame 112 Mc Rec ltac:(lia) eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:ordinary_recipient_cells call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold gas_cell in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=preparation_outcome raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[finish_or_error]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(authorization_count_cut call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet)msg fence first owns
Mc (proj1 Live) Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & CountKeep & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names & Dom & Byte & (hp & h & P & Q & Le) & Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns (proj1(proj1(proj1 Live)))
Region H Q Le _ _ Dom Byte _ LogBefore CountKeep Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same (ex_intro _ depth(conj To(conj Eq Inside))) Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia) Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region
(mapped_preserved _ head _ _ Run (path_mapped _ _ _ _ Mc Site)) (f_equal (@globals _ _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End) _ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal (@memory _ _) End:memory y=memory last)).
Qed.
End Tail.
End QaGF.

Module Qaen.
Import Qaeb Qac.
Import lemmas.
Import Qu8 QMb QCo QGB QoG QiL QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QmU QY QT Qah Qca QiQ QU Qk9 Qtt QdM Qbn Qcm QZ Qaq Qbg QgZ QaK Qep Qa4 QQ QaR Qd2 Qet Qrq QZZ Qt8 Qab Qbz Qh7 Qvg QfA Qan QJ QaY Qbt Qag QkK QdI QgP QeO Qaa QaQ QN QG Qdd Qad Qbs QxX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QaVF Qam2 Q54 Qwn Qli QpM QnX Qae.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+journal_bytes<=w2n tx.

Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation D:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma same_journal (s t:S):
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee St.
pose proof Gr as(hp & old & fresh & warm & Ptr & _).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _) ltac:(now rewrite Gl) ltac:(now rewrite Gl) Dom Byte _ Bound ltac:(now rewrite Gl) Fee St).
intros;now rewrite (f_equal fst Eq:memory t=memory s).
Qed.

Theorem depth_replay (after depth finish handler:S) v:
runtime_tables_owning after bs tx msg fence first owns ->
fee_links tx log after ->untouched_storage after tx fence ->
reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
mapped depth ->active_child depth ev ->frame_record ev ->handler_frame_cells ev ->
D depth ->owns fence(w2n first-w2n fence) ->
evaluate(depth_prepare,depth)=(preparation_outcome true v,finish) ->
lower<=clock finish ->state_frame handler=state_frame finish ->
(forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare depth site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->J call ->J y) ->

fee_links tx log handler /\untouched_storage handler tx fence.
Proof.
intros Gr Fee St Hit Eq M Active Rec Cells Data Own Run Cut Same Calls.
pose proof(same_journal after depth Gr Own Eq (reached_domain _ _ _ _ Hit)
(Qbg.reached_byte_order _ _ _ _ Hit) Fee St)as Seed.
destruct(depth_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
Bound depth finish _ M Active Rec Cells (conj Data Seed) Own Run ltac:(simpl;auto) Cut Calls)as(F & Links & Stored).
refine(same_journal finish handler (proj1(proj1(proj1 F))) Own _ _ _ Links Stored).
- exact(f_equal memory_globals Same).
- exact(f_equal memaddrs Same).
- exact(f_equal be Same).
Qed.
End Depth.
End Qaen.

Module Qa02.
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
Import QbN QY QHG QFE QZ QaE QoG QiL QGr QIk QN Qam Qar QaJ Qad QaS Qdp.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import QCo Qbk QaQ Qq7 QIe.
Lemma fee_links_allocation {F}(e site:state 64 F)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->
table_heap_frame e site hp top ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->fee_links tx log site.
Proof.
intros Group [H Last Al [Grow _] Bs Ts D B Keep] Below Key (Links & OldJournal).
pose proof Group as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
split.
- refine(payment_links_packet e site bs tx msg fence first hp top owns hp 0 Group H Last Grow ltac:(lia)
(or_intror eq_refl) Bs Ts D B _ Links).
intros x Bound _;exact(Keep x Bound).
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
unfold contained_word in In;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qa02.

Module Qa2h.
Import Qit QYn.
Import panLang.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhU Ql2 Qq9 QmF QZ QqE Qc9 Qac QbL QkL QN Qam Qar Qh1 Qok Qad QbV Qdo.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qcx QkF QkM Qew QaH QaQ.

Import QmB Qah QaW QU Qkr ProtectedGlobal QaeC QQ QY Qdh Qap.
Import pan_commonProps.


Import Q8T QyN Qang.
Import list.


Import QaAt QanV Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QazV QaCZ QazS Qawc QadY Qvg Qd2 QaK Qai Qaq QaW ProtectedGlobal Qah QeX QU QaA QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import QpM QaGr QaNz.
Import Qas QT Qd5 QKR QB3 Qre Qa4 QQ Qab QeM Qan QJ QayP QaIf Q5B Qdw QN Qam Qad Qao QadY Qdp.
Open Scope N_scope.

Import alignment.

Import Qamg QaeW Qc1 Qahd QaP QmL QIe Q8T.


Import Q7Z Qau QiL QM9 QgK Q5B.
Local Example restore_keeps_ev:
call_global_check (strlit "ev")(preserves_key (strlit "ev") 9)(function_body guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem replay_handler_cache (start h t:S) child msg bank rv bs pl rows n bo arr tx log buf address fence first floor packet:
mapped h ->frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->
has_word h(strlit "prep_reservoir")bank ->
caller_table_links h ->creation_journal_bounds bs tx log bo arr floor ->
floored_live h bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
cache_journal_clear h bs arr tx log ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
process_cache_exit start h bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Mh Fr Ev Msg Bank Links Bounds (prior & Live & Floor) Clear Eval Init.
destruct(returning_handler_error_word h t _ Eval)as(err & Err).
destruct(returning_handler_cleanup h t _ Eval)as(_ & EndRun);rewrite(proj2 cleanup_order)in EndRun.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl EndRun)as(u & Call & Rest).
pose proof(mapped_preserved _ _ _ _ Call Mh)as Mu.
assert(Both:process_cache_exit start u bs arr tx msg fence first packet /\active_child u child /\locals u=locals h).
{ destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & value & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn Look)as ->.
set(en:=set_locals ls(dec_clock h))in *.
split.
- apply(process_exit_frame start z (set_locals (locals h) z) bs arr tx msg fence first packet eq_refl).
refine(restore_process_cache start en z bs pl rows n bo arr tx log buf address msg fence first floor packet value prior
Mh (caller_table_links_frame h en eq_refl Links) Bounds (rollback_live_p_frame h en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live) Floor _ Body _).
{ intros world item Cache Place b len Seg Up Late count i hp r N Lt Slot H Ready No.
exact(Clear world item (live_cache_same en h world item Cache eq_refl eq_refl eq_refl) Place b len Seg Up Late
count i hp r N Lt Slot H (reusable_ready_frame en h hp r eq_refl Ready) No). }
exact(process_exit_frame start h en _ _ _ _ _ _ _ eq_refl Init).
- split;[|reflexivity].
change(active_child z child);unfold active_child.
rewrite(full_globals_sound (strlit "ev") _ (preserves_key_sound (strlit "ev") 9) _ restore_keeps_ev en z _ (proj1 Mh) Body).
exact Ev. }
destruct Both as((world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place &
(hp & Ptr & A & Cap & Low & Ready) & Gap & Apart & Tables) & Evu & Names).
assert(Keys:forall k,List.In k (map strlit ["ws";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;pose proof handler_cache_keys_ok as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 4) cleanup_stores (Check k I) u t _ (proj1 Mu) Rest). }
assert(Words:forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Lo Ne;refine(cleanup_heap_word u t child msg bank err rv a Mu Fr Evu _ _ _ Lo Ne Rest);
unfold has_word;rewrite Names;assumption. }
pose proof Tables as(top & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory u a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite frame_slot_offset in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame u t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+ exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(cache_regions_frame u t hp hp world item Ready (N.le_refl _) (Keys _ (or_introl eq_refl)) Dom Byte _).
intros b len a Reg Cell;pose proof(cache_regions_fit u hp world item Low Ready b len Reg)as Fit.
unfold contained_word in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold segment_apart in MsgGap;lia.
+ split;[exact Gap|split;[exact Apart|]].
refine(runtime_message_field_frame u t bs tx msg fence first owns hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia)
Tables Region Ptr Top A (conj(N.le_refl _)Cap) _ Dom Byte Keep).
intros k [-> | ->];apply Keys;cbn;tauto.
Qed.
End Qa2h.

Module QaQ7.
Import Qco.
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
Import Qaw Qit Qas QY QT Qd7 Qd5 QbHP QaXE Qbly QdM Qbn Qor Qap QZ Qaq QbqN QbEx Qpr Qaj Qbg QaK Qak QaE QbS Qa4 QQ QeT Qkn Qab Qai Qbz QcT Qbd QeM Qex QXm Qaf Qan QJ QbI7 Qac Qwm QbZp QbJD QPY Qdw Qhg Qakx QgP Q0s QbSX QS8 Qaa QN Qam QG Qad Qbk Qos Qao QanB QdJ Qdp.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import QnX QaAT Qli Qnq Q1H QkF Qaw QaQ Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.


Import Qwn QLk QoJ QzL QbI Qbe QafL Qad Qae.
Import alignment.
Import lemmas.


Import QbI1 QSc Qabk QVw.

Lemma wrapper_tx_rows (s en after:S) bs tx msg fence first packet stop h owns:
message_tables_owning s bs tx msg fence first owns ->
cold_message_rows s bs tx fence ->
table_heap_frame s en packet stop ->table_heap_frame en after h h ->
tx_rows_ready after tx.
Proof.
intros (p & _ & _ & _ & H & _ & _ & _ & Tx & Fm & Mf & Fp & _) Cold
[Ptr Top _ [Mono _] _ _ Dom Byte Keep]
[Ph Th _ _ _ _ D B K].
pose proof(eq_trans(eq_sym H)Ptr)as EPtr;injection EPtr as <-.
pose proof(eq_trans(eq_sym Top)Ph)as EPh;injection EPh as <-.
pose proof(tx_rows_of_cold s bs tx fence p Cold H ltac:(lia))as R.
pose proof(tx_rows_ready_low s en tx p stop R H Top Mono Dom Byte ltac:(lia) Keep)as Mid.
exact(tx_rows_ready_low en after tx stop stop Mid Top Th (N.le_refl _) D B ltac:(lia) K).
Qed.

Lemma loop_head_tx_rows (after call head:S) tx written:
tx_rows_ready after tx ->memory_globals call=memory_globals after ->
memaddrs call=memaddrs after ->be call=be after ->
heap_ptr_at call written ->w2n tx+72<=w2n written ->
written_frame call head written ->tx_rows_ready head tx.
Proof.
intros Rd Eq D B H Fit (_ & Dh & Bh & (hp & top & Hp & Ht & Le) & Keep).
pose proof(eq_trans(eq_sym H)Hp)as EHp;injection EHp as <-.
assert(Ha:heap_ptr_at after written)by(unfold heap_ptr_at;rewrite<-(f_equal snd Eq:globals call=globals after);exact H).
assert(R:tx_rows_ready call tx).
{ refine(tx_rows_ready_low after call tx written written Rd Ha H (N.le_refl _) D B Fit _).
intros a _;rewrite(f_equal fst Eq:memory call=memory after);reflexivity. }
exact(tx_rows_ready_low call head tx written top R H Ht Le Dh Bh Fit (fun a Bound=>Keep a(or_introl Bound))).
Qed.
End QaQ7.

Module QblX.
Import QhY.
Import Qby Qde.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QbL QaJ Qeh.

Import QaZw Qr1 QaIa Qads Qdw Qdp QdE Q5C.
Import Qa3o QaCF.
Import QuW Qayo Qas Qaw QnR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QHq Qcx QkF Qli QpM QmB QhU QI5 QW2 Qdo.
Import Parameters.


Import Qa3q Qarn Qc1 Qhq.
Definition cache_below (s:S) cut:=
forall world item,live_cache s world item ->witness_storage_cache s cut world item.

Lemma cache_below_seed (s:S) cut:heap_ptr_at s cut ->cache_below s cut.
Proof.
intros H w i (h & Ptr & _ & _ & _ & Ready).
pose proof(heap_fold s cut h H Ptr)as ->;exact Ready.
Qed.

Lemma packet_lookup (start s t:S) hp top cut bs pl rows n bo arr tx log buf msg fence first packet
(other:word 64->N->Prop):
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
w2n bs<=w2n cut ->w2n cut<=w2n hp ->
(forall a,w2n a+8<=w2n cut ->memory t a=memory s a) ->
lookup_kept s t bs tx msg other ->cache_below s cut ->
runtime_tables_owning s bs tx msg fence first other ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
cache_below t cut /\creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Bound Span Mem Read Below More
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof(Below world item Live)as Old.
pose proof(witness_cache_word_frame s t cut cut world item Old (N.le_refl _) Dom Byte W (fun a _=>Mem a))as NewCut.
assert(New:live_cache t world item).
{ pose proof Live as(_ & _ & _ & _ & Low & _).
exists top;exact(conj Top(conj Al(conj(proj2 Grow)(conj Low
(witness_cache_word_frame s t cut top world item Old ltac:(lia) Dom Byte W (fun a _=>Mem a)))))). }
assert(P:cache_placed t world bs).
{ destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Old as(_ & (_ & Slot) & Size & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros;apply Mem;lia. }
assert(Frame:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X).
{ intros X RT.
pose proof(join_reservations s bs tx msg fence first other X More RT)as Both.
pose proof(runtime_read_transport s t bs tx msg fence first other _ hp top Both (fun _ _ O=>or_introl O)
H Read Top Al Grow BG TG Dom Byte)as Next.
exact(runtime_table_restriction t bs tx msg fence first _ X (fun _ _ O=>or_intror O)Next). }
split.
- intros w i Actual;destruct(live_cache_unique t world item w i New Actual)as(-> & ->);exact NewCut.
- split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End QblX.

Module Qc1G.
Import QbV.
Import QhY.
Import Qby Qde.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QbL QaJ Qeh.

Import QaZw Qr1 QaIa Qads Qdw Qdp QdE Q5C.
Import Qa3o QaCF.
Import QuW Qayo Qas Qaw QnR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QHq Qcx QkF Qli QpM QmB QhU QI5 QW2 Qdo.
Import Parameters.


Import Qa3q Qarn Qc1 Qhq.

Import QblX Q54.
 
Lemma cache_below_instance (s t:S)cut world item:
cache_below s cut ->live_cache s world item ->live_cache t world item ->cache_below t cut.
Proof.
intros Low Old New w i Actual.
destruct(live_cache_unique t world item w i New Actual)as(-> & ->).
destruct(Low world item Old)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit & _).
destruct New as(_ & _ & _ & _ & _ & W & Slot & B & Room & Base & Width & Stride & Min & K & N & O & _ & Body).
exact(conj W(conj Slot(conj B(conj Room(conj Base(conj Width(conj Stride(conj Min(conj K(conj N(conj O(conj Limit Body)))))))))))).
Qed.

Lemma cache_below_header (s t:S) cut world item bs:
cache_below s cut ->live_cache s world item ->cache_placed s world bs ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
cache_below t cut.
Proof.
intros Low Old (_ & _ & _ & tab & _ & _ & _ & _ & Eq & Span & _) G Keep w i New.
pose proof Old as(h & _ & _ & _ & _ & Key & (_ & Field) & _ & Room & Ready).
pose proof New as(top & _ & _ & _ & _ & Key' & (_ & Field') & _ & _ & Ready').
rewrite G,Key in Key';injection Key' as <-.
unfold gas_cell in Field,Field';rewrite Eq in Field;injection Field as ->.
rewrite Keep in Field' by(rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia).
rewrite Eq in Field';injection Field' as Addr.
assert(Word:forall j,j<=80 ->read_table_word t (table_address item) j=read_table_word s (table_address item) j).
{ intros j J;unfold read_table_word,gas_cell;rewrite Keep;[reflexivity| |];rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
assert(Id:i=item).
{ rewrite <-(read_reusable_instance t top i (fresh_instance_is_reusable t top i Ready')),<-Addr.
rewrite <-(read_reusable_instance s h item (fresh_instance_is_reusable s h item Ready))at 2.
unfold read_table_instance;repeat rewrite Word by lia;reflexivity. }
subst i;exact(cache_below_instance s t cut world item Low Old New world item New).
Qed.
End Qc1G.

Module QasE.
Import QbV.
Import QhY.
Import Qby Qde.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QbL QaJ Qeh.

Import QaZw Qr1 QaIa Qads Qdw Qdp QdE Q5C.
Import Qa3o QaCF.
Import QuW Qayo Qas Qaw QnR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QHq Qcx QkF Qli QpM QmB QhU QI5 QW2 Qdo.
Import Parameters.


Import Qa3q Qarn Qc1 Qhq.

Import QblX Q54.

Import Qc1G QPD QgP Qap QjX QdJ Qc9 QVw QFF Qoj QkW Qax Qah QQ Qbt Qag Qbg.

Definition auth_band (start:S) (bs a:word 64):=
w2n a+8<=w2n bs /\w2n sponge_frontier<=w2n a /\digit_workspace_before start a /\input_nibble_order start a.

Lemma auth_band_cases (start:S) bs pl bo frame msg tab a:
(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a ->
(wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a) \/auth_band start bs a.
Proof. tauto. Qed.

Local Example auth_ws:keeps_key(strlit "ws")outside_state_init deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma authorization_cache_bound (start after call head u:S) q ls bs arr tx msg fence first packet written:
mapped call ->memory_globals call=memory_globals after ->
heap_ptr_at call written ->written_frame call head written ->w2n bs<=w2n written ->
reached deleg_body call q u ->
process_cache_exit start after bs arr tx msg fence first packet ->
(forall a,auth_band start bs a ->memory(set_locals ls(dec_clock u))a=memory head a) ->
cache_below(set_locals ls(dec_clock u))written.
Proof.
intros M Eq H (_ & _ & _ & _ & Words) Bound Path
(world & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live & _) Keep.
assert(G:globals call=globals after)by exact(f_equal snd Eq).
assert(Ptr:heap_ptr_at after written)by(unfold heap_ptr_at in *;now rewrite <-G).
refine(cache_below_header after _ written world item bs (cache_below_seed _ _ Ptr) Live Place _ _).
- change(FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals after)(strlit "ws")).
rewrite (proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 M) auth_ws Path)),G;reflexivity.
- intros a Lo Hi;rewrite Keep.
+ rewrite Words by(left;lia);now rewrite(f_equal fst Eq:memory call=memory after).
+ destruct Work as(Front & _ & (digits & Hp & Early) & nib & Nib & NibEarly).
split;[exact Hi|split;[lia|split]].
* intros d Hd;unfold heap_ptr_at in Hp,Hd;rewrite Hp in Hd;injection Hd as <-;lia.
* intros k K;rewrite Nib in K;injection K as <-;lia.
Qed.
End QasE.

Module Qam3.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QRS Qbt QeR Qag Qab QQ QG Qaf QJ Qan Qaa.
Open Scope N_scope.

Import QHC Qjv Qbl Qce QN QT QaY QbC Qa4 QdM Qbg Qao.
Local Opaque evaluate guest_table guestAst.


Import Qoj QFF.

Import SourceSemantics Parameters.
Import Quf QYH Qafh QaeH QdI QkK Qep Qhx QxD Qbw QZ Qad Qae Qbg.

Import QuT Qa7 QEt QVX.

Import Q85 Qu8 Q54 Qam2 Qaq Qca.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QHq Qye QaQ QaH Qa2 Qaw Qam Qbh QauG.
Section LoopRegions.
Context (start head:S) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex.

Local Definition Inv (s:S):=layout s /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a.
 
Definition reserved_loop_live u:=Inv u /\Data u.

Theorem reserve_loop (s:S) fresh:
reserved_loop_live s ->runtime_tables_owning s bs tx msg fence first fresh ->
(authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first fresh s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first fresh /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a) /\
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end fresh ev addresses s.
Proof.
intros (((hp & a0 & b0 & X & H & A & Cap & Pair & Bound & Pre & Cov & RC & Idx) &
((RT & Cat) & Sep) & Tb & Wt) & _ & Rest) New.
split;[split;[|exact(conj(conj(conj New Cat)Sep)(conj Tb Wt))]|exact(conj(conj(conj New Cat)Sep)Rest)].
exists hp,a0,b0,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[exact Pair|split;[exact Bound|split;[exact Pre|split]]]]]].
2:{ exact(conj(read_covered_scan_swap s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns fresh X New RC)Idx). }
intros h' os' fs' ws' H' O' R' W' Group'.
destruct RT as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _).
unfold heap_ptr_at in Ptr,H';rewrite Ptr in H';injection H' as <-.
assert(Os:os=os').
{ apply(bound_reusable_rows_unique s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(bound_reusable_rows_unique s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))). }
assert(Ws:ws0=ws').
{ apply(bound_reusable_rows_unique s h h msg _ ws0 ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_intror I)))). }
subst os' fs' ws'.
exact(Cov h os fs ws0 Ptr O R W Group).
Qed.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Lemma reserved_loop_same s t:mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
reserved_loop_live s ->reserved_loop_live t.
Proof.
intros M E D B (A & C);split.
- destruct A as(L & Gr & Pair & Words).
pose proof Pair as(h & a & b & Ptr & Al & Max & _).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
split;[|split;[exact(registered_scan_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+ refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h h Ex L (proj2 Gr) M Ptr Top Al (conj (N.le_refl _) Max) _ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+ exact(authorization_tables_frame s t written second h h Pair Ptr Top Al ltac:(lia) D B (fun c _ _=>f_equal(fun m=>m c)Mem) ltac:(lia)).
+ intros;rewrite Mem;auto.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses s t rec owned M (f_equal snd E) D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Lemma reserve_forget s:reserved_loop_live s ->
authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch s /\Data s.
Proof.
intros ((L & Rest) & Dat);exact(conj(conj(authorization_layout_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Ex L)Rest)Dat).
Qed.
End LoopRegions.
End Qam3.

Module Qbjv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QRS Qbt QeR Qag Qab QQ QG Qaf QJ Qan Qaa.
Import QHC Qjv Qbl Qce QN QT QaY QbC Qa4 QdM Qbg Qao.
Import Qoj QFF.
Import QuT Qa7.
Import Base.
Import words alignment.
Import lemmas.
Import QU Qlr Q2A Qc8 Qcj QdS Qa7 Qdy QJ Qaf.
Import QFF QaL QtU QaqB Qao Qan QuT.
Import Q84 QaB QaZ Qhx QN5 Qmd Qod QT QQ Qab QN QZ Qac Qabz QRp QbI Qam.
Import SourceSemantics Parameters.
Import Qcv Qsb QbR Qju QgR Qf2 Qck QaP QcK.
Import QaO QG QqV QhN QgY Qc2 QcC Qax QdM QaY Qaa Qae Qad.
Import QYH QQc.
Open Scope N_scope.

Import Qas0.
Definition outside_capture f:=writer_nowarm f &&negb(bool_decide(f=strlit "validate_authorization_checks")).
Lemma outside_capture_cases f:outside_capture f=true ->
writer_nowarm f=true /\f<>strlit "validate_authorization_checks".
Proof.
unfold outside_capture;intros W;apply andb_prop in W as(A & N);split;[exact A|intros ->;discriminate N].
Qed.






Import QbIZ Qbw6 QbXe.
End Qbjv.

Module QanW.
Import Qbjv.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QRS Qbt QeR Qag Qab QQ QG Qaf QJ Qan Qaa.
Open Scope N_scope.

Import QHC Qjv Qbl Qce QN QT QaY QbC Qa4 QdM Qbg Qao.
Local Opaque evaluate guest_table guestAst.


Import Qoj QFF.

Import SourceSemantics Parameters.
Import Quf QYH Qafh QaeH QdI QkK Qep Qhx QxD Qbw QZ Qad Qae Qbg.

Import QuT Qa7 QEt QVX.

Import Q85 Qu8 Q54 Qam2 Qaq Qca.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section loop.
Context (start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s (fun _ _=>False).

Local Abbreviation Inv:=(authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch).
Definition cache_loop_live u:=Inv u /\Data u.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Lemma loop_live_same s t:mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
cache_loop_live s ->cache_loop_live t.
Proof.
intros M E D B (A & C);split.
- exact(authorization_same_data head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch owned ordered s t M E D B A).
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns s t rec owned M (f_equal snd E) D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Import Qas0 QbIZ QQc QaV QBl.





End loop.
End QanW.

Module QapC.
Import QaRP QaX3 QaUT.
Import QasE Qnq.
Import Qam3.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QafL QaS Qa3.
Import Qajx Qahk QanW Q85 QEt QgP QPD Qaq QZ Qqy QbI QcT QaQj Qfe Qc1 QdI Qep.

Import QSc QaFD QatD Qke QIe Qbwm Qbj.
Open Scope N_scope.
Theorem loop_mark_rows {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s(mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
tx_rows_ready s tx ->(forall off,off=16 \/off=48 ->gas_cell t tx off=gas_cell s tx off) ->
tx_rows_ready t tx.
Proof.
intros RT Rin Nrow Slot M T Kk V Run(hq & Hq & Rd)SlotK.
pose proof RT as(h1 & os & fs & ws & Ptr & Al1 & Cap1 & _).
pose proof(QIe.warm_heap_unique _ hq h1 Hq Ptr)as E0;subst hq.
destruct(setter_layout_globals _ t h1 ret M Ptr Al1 Cap1 Run)as(_ & (top & Ht & At & Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(Rd off Hoff)as(kept & Sk & Ready).
destruct(tx_row_specs off Hoff)as(spec & Tin & Eoff).
destruct(List.In_nth_error tx_rows spec Tin)as(j & Nj).
assert(Neq:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact I.
intros E;subst row;cbn in Nrow;lia. }
assert(Sp:gas_cell s tx(record_offset spec)=Word(table_address kept))by(rewrite Eoff;exact Sk).
exists kept;split.
- rewrite(SlotK off Hoff);exact Sk.
- apply(instance_grow_floor t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret spec j kept h1 RT Rin Nj Neq Slot Sp
(fresh_instance_is_reusable s h1 kept Ready)M T Kk V Run).
Qed.

Lemma loop_rows_same {F}(s t:state 64 F)tx:
tx_rows_ready s tx ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->tx_rows_ready t tx.
Proof.
intros(h & H & Rd0)Me Ge Dm Bm.
exists h;split;[unfold heap_ptr_at;rewrite Ge;exact H|].
intros off Hoff;destruct(Rd0 off Hoff)as(r & Sl & Ry).
exists r;split;[unfold gas_cell;rewrite Me;exact Sl|].
exact(ready_frame s t h h r Ry(N.le_refl _)Dm Bm(fun b n c _ _=>f_equal(fun m=>m c)Me)).
Qed.
End QapC.

Module Qas4.
Import QCo QGB QMb Qaen QaE QiL Qaz.
Import QapC QSc Qabk Qabl Qawk.
Import Qc8 QRS Qbt Qjv Qce.
Import Qam3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu Qa4 Qay Qaap Qacs Q5t QjC Qqr Qnb Qat QJ QQ QeR QaQ QgP Qfe Qam QkK QdI Qep Qae Qad Qbj Qa2 QZ QU QbK Qab Qak QN QT QHA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qns Q4K Qbl Qag Qac QHC Qan QaY QaW Qah ProtectedGlobal Qab4 Qrn QaO QeM Q5V Qao.
Import Qb7 QbC Qfd Qsk.

Import QKg Q79 Qu8 Qapm Q54 Qam2 QG Qaq QY QZ Qbg QdM Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import QanW Quf Q85 QVX QMa QEt.
Definition loop_readers:=map strlit ["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example read_checked:forallb(phrase_tree_check account_atom account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.

Definition loop_rollback (bs tx log fence:word 64)(u:S):=
w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n log /\w2n log+journal_bytes<=w2n tx /\
fee_links tx log u /\untouched_storage u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.

Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_read_sites (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Local Definition reader_plan (b:prog 64):=invariant_check (fun q=>account_atom q ||pure_statement q) (phrase_tree_check account_atom account_leaf 8) b.
Lemma getter_plan: reader_plan(function_body guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_read_body input ctxt s0 k (call z:S) body r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped call ->reader_plan body=true ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached QG.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial (Witness & Calls).
set(Live:=fun s=>P s /\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm ((Init0 & Rows0) & Trk);split.
2:{ intros First;destruct(Trk First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t (proj1(proj1(proj1(proj2 Init0)))) Region E Dm Bm Fee St). }
split;[|exact(loop_rows_same s t tx Rows0 (f_equal fst E)(f_equal snd E) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }

assert(Atom:forall q u o v,account_atom q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->launch_flow o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply account_witness_site_exact in A;subst a;destruct(Witness u o t At Run Out Time (proj1 Prior))as(Post & TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+ destruct(dispatch_set_site_exact a A)as[tab ->].
destruct(dispatch_set_exit tab u t o (proj1(path_mapped _ _ _ _ (M:mapped call) At)) Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
refine(Same fin (set_locals(locals u)fin) (mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl _).
destruct(Calls (dispatch_set_call tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl))) ltac:(discriminate) At (conj eq_refl eq_refl) En SetRun I Time
(proj1(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior)))as(Post & Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior) I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->calls_here q g xs ->
QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t (or_introl Good) Other At H En Run Out Time (proj1 Prior))as(Post & Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root (entry_reached body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior & Track0).
destruct Prior as(((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0).
destruct(quiet_call_finishes_as_return u t (strlit "acct_empty") xs p loc sh o (proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(empty_account_floor (w2n h)sub t _ Mu (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run I)as(top & Top & Grow).
destruct(empty_account_alignment sub t _ Mu (ex_intro _ h(conj Ptr Al)) Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(full_globals_sound name _ (preserves_key_sound name 5) (function_body guestFn_acct_empty) (Check name K) sub t _ (proj1 Mu) Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns (proj1 Gr) Region Ptr Top
(proj1 Grow) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Before _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_count sub t _ (proj1 Mu) Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\index_message_separation t msg).
{ exact(registered_scan_handler_field sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold heap_ptr_at in H0;rewrite Ptr in H0;injection H0 as <-.
exact(tx_rows_ready_low sub t tx h top Rows0 Ptr Top (proj1 Grow) Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B (fun c Fit=>Keep c ltac:(lia))).
* exact(authorization_tables_frame sub t written second h top Pair Ptr Top Align Grow Dom B (fun c _ Fit=>Keep c ltac:(lia)) ltac:(lia)).
* pose proof(authorization_tables_floor sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(empty_account_high input ctxt s0 k sub t a v D Reach High Run).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_ws sub t _ (proj1 Mu) Run).
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub t bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(empty_account_high input ctxt s0 k sub t (ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:preserves_phrase body call Live body).
{ refine(mapped_invariant_check body call Live (fun q=>account_atom q ||pure_statement q) (phrase_tree_check account_atom account_leaf 8) body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(reached_return_time _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia) Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & B & _).
exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound a Good s t o (proj1 Ms)Run) Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(entry_reached body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(reached_return_time _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(checked_phrase_tree body call Live lower account_atom account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry (path_mapped body call _ _ M V) eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I)) Eval);destruct r;exact Flow || contradiction.
Qed.

Theorem loop_read_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->List.In f loop_readers ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
calls_here site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached QG.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial (Witness & Calls).

refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial (conj Witness Calls)).
rewrite(Qc8.entry_body _ _ _ _ _ _ (proj1 M) Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End Qas4.

Module QaE9.
Import Qak QQ Qbt Qbg.
Import Qae QdM Qaq.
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
Import Qav Qah QQ QG Qaf QJ Qan Qaa Qab Qad Qa4 Qak2 QaP Qap Qbo Q6z QRp Qoj QbC Qd2 Qc8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QcW QhR Qr6 QkW Qax QjX QanW Qu8 Qazm QpM Qwn Q0s Qc9 Qcx QhU QIm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition recover_site(p:prog 64):=match p with
| panLang.Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority")
| _=>false end.
Local Example observe_recovery:digit_observer_checked recover_site=true.
Proof. vm_compute;reflexivity. Qed.
Local Example recovery_ws:keeps_key(strlit "ws")outside_state_init recovery_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_cache_band input ctxt s0 k (x t:S) site args b ls rt o hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->finish_or_error o ->heap_ptr_at entry hp ->w2n hp<=w2n heap_limit ->
(forall a,w2n sponge_frontier<=w2n a ->digit_workspace_before start a ->w2n a+8<=w2n hp ->memory t a=memory entry a) /\
(forall a,scratchStart<=w2n a ->memory t a=memory entry a) /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws").
Proof.
intros D start G Here Enter entry Run Fin H Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Mark:recover_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(reached_digit_workspace start x recover_site site M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) observe_recovery Mark G)as(digits & Hp & W & _).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
split;[|split].
- intros a Sp Dig Hi.
assert(Al8:allocated_through(w2n a+8)(globals entry))by(exists hp;auto).
refine(recovery_cell_frame start entry a digits M(declaration_base _ _ _ D)Re Al8 Sp (Dig _ Hp) _ o t Run ltac:(destruct o;[exact Fin|exact I])).
intros q u Path;rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (proj1(path_mapped _ _ _ _ M Re))
(eq_refl:keeps_key workspace_key post_workspace_function recovery_body=true)Path));exact W.
- intros a High;exact(run_memory_cell recovery_body entry a Cx(initialized_recovery_writes input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _)
(Qbo.checked_callee _ _ _ _ _ _ Cx Enter)o t Run).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (_,entry) Cx recovery_ws _ _ Run).
Qed.
End QaE9.

Module QblY.
Import Qas4 QSS QaW QiL QaE QCo QGB Qaz.
Import QapC QSc Qabl.
Import QasE Qnq.
Import Qar.
Import Qak QQ Qbt Qbg.
Import Qae QdM Qaq.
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
Import Qav Qah QQ QG Qaf QJ Qan Qaa Qab Qad Qa4 Qak2 QaP Qap Qbo Q6z QRp Qoj QbC Qd2 Qc8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QcW QhR Qr6 QkW Qax QjX QanW Qu8 Qazm QpM Qwn Q0s Qc9 Qcx QhU QIm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaE9 Q18 QabB QZD QZi QKw QaQ QdI QCc Quf QEt Qzu QZ QgP Qfe QPD Qam QY QIe Qhz Qbj QaX Qli QI5 Qbd.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)recovery_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_rollback input ctxt s0 k (x t:S) site args b ls rt o bs pl tx log msg fence first written second (owns:word 64->N->Prop) :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->finish_or_error o ->
owns(n2w 88)(w2n bs+80-88) ->owns (block_key_address bs) 64 ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
runtime_tables_owning entry bs tx msg fence first owns ->authorization_tables entry written second ->
loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb (BSKey & KeyLog & LogTx & Fee & St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(finish_resumes o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns (block_key_address bs) (w2n pl)
ltac:(lia) BSKey KeyLog KeyOwn Pre RT H Ht Sp1 (Names _ (or_introl eq_refl))
(Names _ (or_intror(or_introl eq_refl))) Dm Bm (fun a Lw Hi _=>Band a Lw Hi) LogTx
(full_globals_sound _ _ (preserves_key_sound _ 8) _ recovery_count entry t _ (proj1 Me)Run) Fee St).
Qed.
End QblY.

Module QdA4.
Import Qde Qaf5.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL Qds QdK.
Import Qvq QIA QY0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QbI QPq QdI QZw QnZ.
Import QcT Qds QY0 QGA Qep Q9n QadM QgZ.
 
Theorem fresh_warm_directory_reads {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:
catalog_directory s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns warm ->List.NoDup(map table_address warm) ->
catalog_warm_rows s hp parts records zones msg ->owns msg 176 ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
gas_cell s msg 152=Word dst ->
(forall row,List.In row warm ->table_address row=dst ->instance_ready s hp row) ->
owned_query 20 owns key ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
exists top later,let more:=external_regions parts hp top in
w2n hp<=w2n top /\directory_growth hp parts records zones more records zones /\catalog_directory t top dir more records zones /\
catalog_warm_rows t top more records zones msg /\List.Forall2(represents_block_row t msg)message_access_rows later /\
reusable_instance_group t top owns later /\(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,directory_read_piece s hp dir parts records zones b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong (Fit & Query) M T K V Run.
pose proof(catalog_bound_warm_rows s hp parts records zones msg Heat warm Bind (fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & _);change(gas_cell s msg 152=Word(table_address item))in S;
change(table_bytes item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->table_address item<>table_address r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
assert(Q:forall x,query_words key(table_bytes item)x ->exists b len,other_segments owns rest b len /\contained_word b len x).
{ rewrite Bytes;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(mixed_insert_preserves_directory s t hp owns item rest key value dir parts records zones ret M ltac:(congruence) K V Q ltac:(congruence)
Ne Bounds Dir A Max (Strong item(or_introl eq_refl)(eq_sym Addr)) Gr Sep Run)
as(top & arrays & Ptr & Al & Span & Final & Growth & New & Group & SepNew & ReadCells & Keep).
assert(WordFrame:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(represents_block_row t msg)message_access_rows(replace_arrays item arrays::rest)).
{ apply(updated_row_bindings t msg _ [] item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
exists top,(replace_arrays item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame ReadCells)))]]]].
split;[exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ (proj1 Heat) (proj2(proj2(Bounds _ _ Msg))) Growth)|].
exists(replace_arrays item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL QdK.
Import Qvq QIA.
Import QbI QPq QdI QZw QnZ.
Import QcT Qds QY0 QGA Qep Q9n QadM QgZ.
Import Qaf5 Qagk Qagl.
Import words alignment.
Import Qadr QeS Qar QaX Qam QhT Qde QiJ Qcw Qng QOG QfI QkV Qva Qxw Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Import QRb QOl QaH.
Import Q1v QbI Qtw.
Import Qafg Qacy Qb2.
Import Parameters.
Import Qar Qjm QaX QaeB QgC Qbh QeE Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import QxY QlT QkB QAU QAp QDo Qei QcU Qeh Qke.
Import Qacy.
Import Qab5.

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qvq QVt QbI QcT.
Import QIA QkL.
Import Qagm Qaet Qb2 Qjz Qlz.
Import QagK Qadc.
Import QCc Qhz Qil.
Open Scope N_scope.



 
Theorem fresh_warm_cover {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
index_message_separation s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
gas_cell s msg 152=Word dst ->
(forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->instance_ready s h target) ->
owned_query 20 owns key ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X /\index_message_separation t msg) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(RunTables & Catalog) Index Bo To Fence Slot Strong Query M T K V Run.
destruct(runtime_warm_insertion s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final & Frame).
split;[|exact Frame].
set(extra:=fun (top:word 64) parts records zones=>(catalog_protected_region parts records zones packet bytes /\catalog_warm_rows t top parts records zones msg) /\
(forall b len,directory_read_piece t top dir parts records zones b len ->X b len)).
assert(After:packet_catalog_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h ps rs zs=>extra h ps rs zs /\index_message_separation t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto))as Global.
refine(transport_packet_catalog_fields s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep ((Packet & Heat) & Cov).
destruct(warm_insertion_regions_ready s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx
(fun r I=>proj1(proj1 Group r I)))as(Bounds & warm & Bind & Unique & Gr).
set(ext:=warm_insertion_regions owns msg old fresh index)in *.
destruct RunTables as(h & os & fs & ws & H & A & Max & _);unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Q:owned_query 20 ext key).
{ split;[exact(proj1 Query)|intros a W;destruct(proj2 Query a W)as(b & len & O & C);exists b,len;split;[left;exact O|exact C]]. }
destruct(fresh_warm_directory_reads s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat
(or_intror(or_introl(conj eq_refl eq_refl))) Bounds Slot (fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))
Q M T K V Run)
as(top & later & Grow & Step & EndDir & Heated & BoundRows & NewGroup & Keep & ReadCells).
exists top,(external_regions parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r & [->|I] & Piece)]].
+ now left.
+ now left.
+ right;right;now left.
+ right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(registered_packet_after_growth s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(directory_read_piece_origin s t hp top dir parts(external_regions parts hp top)records zones Dir
(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
refine(index_message_separation_from_rows t msg top index later _ _ BoundRows (fun r I=>proj1(proj1 NewGroup r I)) _).
+ now rewrite Global.
+ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+ intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h & ps & rs & zs & old & fresh & index & H & D & B & Tx & Group & Rdy & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heated & IX) & Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End QdA4.

Module Qc1H.
Import QaDg.
Import Qhx QxD Quz.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import Qajx Qahk QanW Q85 QEt QgP QPD Qaq QZ Qqy QbI QcT QaQj Qfe Qc1 QdI Qep.
Import QauG Qarm QabO QIe QaoA QkB Q43 QQQ Qhq Qbe QkL QIA QiI Qcr QbV Qbh QbL Qhz QJ6.
Open Scope N_scope.


Import QVt QcFZ Qeh QdA4 QbL Quf QVX Qde Qhz.
Theorem fresh_warm_layout_scan {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (dst key value:word 64) ret:
mapped s ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->
index_message_separation s msg ->
runtime_tables_owning s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
gas_cell s msg 152=Word dst ->gas_cell s dst 72=Word(n2w 0) ->
w2n key+20<=dimword 64 ->
(forall x,query_words key(20)x ->exists b len,Kx b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex /\
(registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns /\index_message_separation t msg) /\
runtime_tables_owning t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\
(forall b len a,owns b len \/Kx b len ->contained_word b len a ->memory t a=memory s a) /\
(forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell) /\
gas_cell t dst 72=Word(n2w 0).
Proof.
intros M Lay Ix KR Sub Slot Free Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp & a0 & b0 & X & H & Al & Cap & Group & Bound & Pre & Cov & RC & IxCov).
assert(GroupB:instance_group s hp(below_owns prefix_base written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R & Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(layout_owns_authorization_pair s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>other_segments owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:runtime_tables_owning s bs tx msg fence first K)by exact(combine_runtime_regions s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)
by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,query_words key(20)x ->exists b len,K b len /\contained_word b len x).
{ intros x W;destruct(QK x W)as(b & len & Kb & C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(read_covered_scan_swap s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).

assert(Strong:forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->instance_ready s h target).
{ intros h target P R E;apply(instance_ready_without_free_nodes s h target R);now rewrite E. }
destruct(fresh_warm_cover s t X bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first dst key value ret K RCK Ix
(OwnsK _ _ Bo)(OwnsK _ _ To)(OwnsK _ _ Fo) Slot Strong(conj Fit QKK) M T Kk V Run)as((RCt & Ixt) & FrK).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof KK as(h1 & os & fs & wl & Ptr & _ & Lim & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & Bl & Tl & Wl & GK & ND & Bnd).
pose proof(warm_heap_unique s h1 hp Ptr H)as E1;subst h1.
assert(G:reusable_instance_group s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R & A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }

inversion Wl as[|spec item tail rest Fields Rest];subst wl.
destruct Fields as((_ & SlotI) & Dw & _).
change(gas_cell s msg 152=Word(table_address item))in SlotI;change(table_bytes item=20)in Dw.
assert(Ai:table_address item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(It:List.In item((os++fs)++item::rest))by(apply in_or_app;right;now left).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:has_word s(strlit "t")(table_address item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->apart_from(fun c k=>c=base /\k=bytes)item ->
contained_word base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(reusable_set_segment s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(apart_single_outside item bq nq Ap)Cc). }

assert(Q:forall x,query_words key(table_bytes item)x ->exists b len,other_segments K((os++fs)++rest)b len /\contained_word b len x).
{ rewrite Dw;intros x W;destruct(QKK x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(mixed_ordered_insertion s t hp K (os++fs) item rest key value ret M Ti Kk V ND Bnd Q ltac:(congruence) H Al Cap (Strong hp item H Ri Ai) GK Run)
as(top & arrays & Ht & At & (Sp1 & Sp2) & Origin & Rm & G2 & _).
set(mv:=replace_arrays item arrays)in *.
assert(Am:table_address mv=dst)by exact Ai.
pose proof(fresh_instance_is_reusable t top mv Rm)as Rmv.
assert(Fown:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(lookup_cover_after_warm s t bs tx msg fence first owns X hp os fs (item::rest) item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv
(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0 & parts & records & zones & old & fresh & index & HPcat & _ & Block & Txw & Group2 & _ & _ & Name & _ & _ & Ready & IxAp & _).
pose proof(warm_heap_unique s h0 hp HPcat H)as E3;subst h0.
assert(Gz:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by exact(block_set_names s t ret M Run(builder_index_name false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(fresh_instance_is_reusable s hp index Ready)as(Bi & Wi & Si & Rix).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rix Bi Si(table_address index)88(or_introl(conj eq_refl eq_refl)))as(H88 & _ & Hh).
assert(Apx:apart_from(fun c k=>c=table_address index /\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.

exact(proj2(Ix hp index H Name Ready(table_address index)88(or_introl(conj eq_refl eq_refl)))(item::rest)item c k Wl(or_introl eq_refl)Ri Sg). }
assert(Hd:unchanged_index_header s t(table_address index)).
{ intros c Cc;exact(Keep(table_address index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(builder_cover_after_warm s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:instance_group t top(below_owns prefix_base written)[auth_row written a0;auth_row second b0]).
{ apply(group_data_frame s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(fresh_instance_is_reusable s hp r(proj1(proj1 GroupB r Ir)))as(Br & Wr & Sr & Rr).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88 & L24 & Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(I2:List.In mv((os++fs)++mv::rest))by(apply in_or_app;right;now left).
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->apart_from(instance_segments row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(pair_group_after_warm_ex s t t hp top X[auth_row written a0;auth_row second b0]mv prefix_base written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:runtime_tables_owning t bs tx msg fence first owns)by exact(runtime_table_restriction t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(read_covered_scan_swap t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/instance_segments mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(read_covered_scan_mono t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+ destruct(Bound base len Xb)as(B1 & B2 & B3);split;[exact B1|split;[exact B2|lia]].
+ destruct Rmv as(Bm2 & Wm2 & Sm2 & Rpm);exact(reusable_table_contents_segments t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(runtime_table_restriction t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+ exact(reusable_set_high s t hp item key value ret Ri H Cap M Ti Kk V Run).
+ rewrite<-Ai;exact(table_contents_free_head t top _ _ _ _ (proj2(proj2(proj2 Rm)))).
Qed.
End Qc1H.

Module QboF.
Import QapC QSc Qabk Qabl Qawk.
Import QaRP QaX3 QaUT.
Import QasE Qnq.
Import Qam3.
Import Qc1H.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import Qajx Qahk QanW Q85 QEt QgP QPD Qaq QZ Qqy QbI QcT QaQj Qfe Qc1 QdI Qep.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_warm_mark (s t:S) key value ret Kx:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->
runtime_tables_owning s bs tx msg fence first Kx ->owned_query 20 Kx key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\tx_rows_ready s tx ->live t /\tx_rows_ready t tx.
Proof.
intros M Fr Sub Pl Bo Link Head Keys (Fit & Cover) T K V Run (((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).

assert(Slot:gas_cell s msg 152=Word tab).
{ unfold gas_cell;rewrite Wt by(right;left;right;left;reflexivity);exact Link. }
assert(Free:gas_cell s tab 72=Word(n2w 0)).
{ unfold gas_cell;rewrite Wt by(right;left;right;right;reflexivity);exact Head. }
assert(Step:forall R:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first R ->
Lay t /\Scan t owns /\runtime_tables_owning t bs tx msg fence first R /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a) /\
gas_cell t tab 72=Word(n2w 0)).
{ intros R RT.
pose proof(join_reservations s bs tx msg fence first owns _ (proj1 Sc)
(join_reservations s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,query_words key 20 x ->exists b len,(Kx b len \/R b len) /\contained_word b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct(fresh_warm_layout_scan s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ tab key value ret M L Ix Full Sub Slot Free Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|exact(conj High Warm)]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(loop_mark_rows s t bs tx msg fence first owns None (Build_record_table 152 20 24 4) tab key value ret (proj1 Sc) ltac:(now left) I Slot M T K V Run Rows0 _).
intros j J;unfold gas_cell;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ exact(eq_trans Warm(eq_sym Free)).
+ apply Mw;lia.
+ apply Mw;lia.
- refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None (Build_record_table 152 20 24 4) tab key value ret M Fr Sub ltac:(now left) I Slot T K V Run _ Data).
intros R _ ((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End QboF.

Module QbTB.
Import QapC QSc Qabk Qabl Qawk.
Import QaRP QaX3 QaUT.
Import QasE Qnq.
Import Qam3.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import Qajx Qahk QanW Q85 QEt QgP QPD Qaq QZ Qqy QbI QcT QaQj Qfe Qc1 QdI Qep.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_read_mark (s t:S) (block:bool) row dst key value ret Kx:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
List.In row(mark_schedule(Some block)) ->
(if block then True else List.In(record_offset row)[8;24;40;56]) ->
gas_cell s (mark_holder(Some block) bs tx msg)(record_offset row)=Word dst ->
runtime_tables_owning s bs tx msg fence first Kx ->owned_query (record_key_size row) Kx key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\tx_rows_ready s tx ->live t /\tx_rows_ready t tx.
Proof.
intros M Fr Sub Pl Bo Link Member Off Slot Keys (Fit & Cover) T K V Run (((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).
assert(Step:forall R:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first R ->
Lay t /\Scan t owns /\runtime_tables_owning t bs tx msg fence first R /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a) /\
(forall h r,heap_ptr_at s h ->reusable_instance_ready s h r ->gas_cell s msg 152=Word(table_address r) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a)).
{ intros R RT.
pose proof(join_reservations s bs tx msg fence first owns _ (proj1 Sc)
(join_reservations s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,query_words key(record_key_size row)x ->exists b len,(Kx b len \/R b len) /\contained_word b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct block.
- destruct(block_leaf_layout_scan_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]].
- destruct(tx_leaf_layout_scan_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Off Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(loop_mark_rows s t bs tx msg fence first owns (Some block) row dst key value ret (proj1 Sc) Member Off Slot M T K V Run Rows0 _).
intros j J;unfold gas_cell;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_ & Sl) & _);change(gas_cell s msg 152=Word(table_address r))in Sl.
assert(E:tab=table_address r).
{ unfold gas_cell in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:instance_segments r(table_address r)88)by(left;auto).
pose proof(ready_segments_below s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ apply Mw;lia.
+ apply Mw;lia.
- eapply(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t (Some block) row dst key value ret M Fr Sub Member);[|exact Slot|exact T|exact K|exact V|exact Run| |exact Data].
+ destruct block;[exact I|];split;[|intros ->;change(List.In 16 [8;24;40;56])in Off];simpl in Off;lia.
+ intros R _ ((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End QbTB.

Module Qbrl.
Import QapC QSc Qabk Qabl Qawk.
Import QaRP QaX3 QaUT.
Import QasE Qnq.
Import Qam3.
Import QboF.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import Qajx Qahk QanW Q85 QEt QgP QPD Qaq QZ Qqy QbI QcT QaQj Qfe Qc1 QdI Qep.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.

Import QaPW Qcs Qfd Qsk Qah QbTB.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).

Theorem loop_mark_site (x z:S) field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->gas_cell head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached QG.entry_call start(dispatch_set_call field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->live call /\tx_rows_ready call tx ->
(match field with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning call bs tx msg fence first Kx /\owned_query 20 Kx key
end) ->live z /\tx_rows_ready z tx.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Hint.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(account_setter_entry x field body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & Fields & Actual).
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z true account_index_table dst key (n2w 1) v Kx Mx Rec Sub Pl Bo Link ltac:(apply in_or_app;right;now left) I Slot R Q Dst Key Val Eval Seed).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false (Build_record_table 8 20 24 32) dst key (n2w 1) v Kx Mx Rec Sub Pl Bo Link ltac:(now left) ltac:(now left) Slot R Q Dst Key Val Eval Seed).
- set(key:=block_key_address bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false (Build_record_table 40 52 56 8) dst key (n2w 1) v owns Mx Rec Sub Pl Bo Link
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(right;right;left;reflexivity) Slot RT _ Dst Key Val Eval Seed).
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call ev 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;left;reflexivity);exact TabChild. }
change(gas_cell call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
exact(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z key (n2w 1) v Kx Mx Rec Sub Pl Bo Link FreeChild R Q Dst Key Val Eval Seed).
Qed.
End Storage.
End Qbrl.

Module QbTC.
Import Qbrl QaMd QCo QGB Qc1 Qaeb QatD.
Import QapC QSc Qabk Qabl Qawk.
Import QaRP QaX3 QaUT.
Import QasE Qnq.
Import Qam3.
Import QboF.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import Qajx Qahk QanW Q85 QEt QgP QPD Qaq QZ Qqy QbI QcT QaQj Qfe Qc1 QdI Qep.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.

Import QaPW Qcs Qfd Qsk Qah QbTB.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).

Theorem journal_loop_mark_site (x z:S) field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->gas_cell head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached QG.entry_call start(dispatch_set_call field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->(live call /\tx_rows_ready call tx) ->fee_links tx log call ->untouched_storage call tx fence ->
(match field with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning call bs tx msg fence first Kx /\owned_query 20 Kx key
end) ->(live z /\tx_rows_ready z tx) /\fee_links tx log z /\untouched_storage z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(account_setter_entry x field body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & Fields & Actual).
assert(Apply:forall side row Kx,
List.In row(mark_schedule side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell call (mark_holder side bs tx msg)(record_offset row)=Word dst ->
runtime_tables_owning call bs tx msg fence first Kx ->
(match side with Some block => (block=true ->row=account_index_table) /\owned_query (record_key_size row) Kx actual|None=>True end) ->
has_word call(strlit "t")dst ->has_word call(strlit "key")actual ->has_word call(strlit "value")(n2w 1) ->
fee_links tx log z /\untouched_storage z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual (n2w 1) v
(join_reservations call bs tx msg fence first owns Kx RT Extra) Member Diff Slot Mx D K V Eval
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
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply (Some true) account_index_table Kx ltac:(apply in_or_app;right;now left) I Slot R
(conj(fun _=>eq_refl)Q) Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply (Some false) (Build_record_table 8 20 24 32) Kx ltac:(now left) ltac:(now left) Slot R
ltac:(split;[discriminate|exact Q]) Dst Key Val).
- set(key:=block_key_address bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(Apply (Some false) (Build_record_table 40 52 56 8) owns
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(right;right;left;reflexivity) Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call ev 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;left;reflexivity);exact TabChild. }
change(gas_cell call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
refine(Apply None (Build_record_table 152 20 24 4) Kx ltac:(now left) I _ R I Dst Key Val).
change(gas_cell call msg 152=Word tab);unfold gas_cell.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.
End QbTC.

Module Qa7q.
Import QZr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qvk.
Import QgU QeN QcY.
Import QqB QdL QeX Qdj QxG Qah Qcm.
Import QJj QxC QjD QMg Qbg Qbs.
Import Qb5 QJf Qbo ProtectedGlobal QaW Qaj.
Import Qad QI7 QsQ Qbx Qau QZ Qae Qgh QPp QlJ Qa9 QAs QaD QJ QaI.
Import lemmas.
Import QZj.
Import extra.
Import Qa1 QeJ QdG Qaee QbT QsU QoO QaG QauS Qar QaX Qbh Qb2 Qd4 QbE.
Import Qmc.
Import QDT Qac Qby.
Local Definition deposit_hash_statement:=
discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "journal_n"].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key (preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Theorem receipt_hash_count {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "journal_n"] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qac.state_frame t=Qac.state_frame fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 32) val (proj1 M) eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
specialize(Grow Fit);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;destruct(seq_return_after q rest c last ret (frame_statement_exit q eq_refl) Tail)as(u & Hash & Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:has_word c(strlit "h")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "code_len")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:keccak_scratch_layout c st pad frontier).
{ destruct Scratch as(St & Pd & Rest);unfold keccak_scratch_layout;unfold c;cbn [set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
destruct(returning_local_call c u None _ _ Hash)as(hbody & hls & hsh & hval & hfin & Hen & Hrun & Hframe & Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs & pc & ls & sh & v & mid & fin & _ & L & _ & Eq & Hit & Updates & ->).
pose proof(path_code _ _ (proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls sh L (set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(V:forall k w,k<>strlit "eq" ->has_word c k w ->has_word en k w).
{ intros k w Ne H;unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm & _ & Bm & _).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(full_globals_sound k _ (@preserves_key_sound F k 6)deposit_hash_statement (All k K) c u None (path_code _ _ (proj1 M)_ _ At) Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du & _ & Bu & _).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V (strlit "h")hp ltac:(discriminate) D)|split;[exact(V (strlit "code_len")n ltac:(discriminate) Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold heap_ptr_at;rewrite Ge,(Keys _ (or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+ intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+ split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St & Pad & Ast & Ap & Sp & Pf).
eapply(keccak_preserves_separate_cell c u (Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h")) st pad hp n a (path_code _ _ (proj1 M)_ _ At) St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt heap_limit);lia.
Qed.

Import QZj.
Import extra.
Import Qba3 Qhj.

Import QaEq Qata Qbk Qay2 Qac Ql5.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key (preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem receipt_account_count {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin /\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold set_code_account_tail in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest s _ _ (frame_statement_exit q eq_refl)Run)as(u & Copy & Tail);
pose proof(reached_child set_code_account_tail s _ _ _ _ (reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(local_account_copy_globals s u (strlit "a")hp M H Al Fit Copy)as(Au & End & _ & Fm & HighCopy).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound (strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest u _ _ (frame_statement_exit q eq_refl) Tail)as(v & Put & Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(increment_eval u _ _ _ Au)).
destruct(ProofBatch0088.Qay2.scalar_descriptor_store u v (increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
destruct(evaluate_invariants _ _ _ _ Put)as(D & _ & Bt & _).
assert(Updated:table_heap_frame s v hp(heap_next hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold heap_ptr_at;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt heap_limit);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest v _ _ (frame_statement_exit q eq_refl) Next)as(z & Commit & Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(returning_local_call v z None _ _ Commit)as(p & ls & sh & value & fin & Ent & Body & Last & Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args & Get & Look & Tick).
assert(Fs:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:has_word v(strlit "a")hp)by(unfold has_word;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as <-|discriminate Get].
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(return_zero_state _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _ (conj Body (conj Last _))))))).
- intros key Key;unfold has_word in Key;rewrite Loc,(frame_slot_sound (strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as <-;reflexivity.
- eapply(table_heap_frame_exit s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(full_globals_sound key _ (preserves_key_sound key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(heap_next hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qa7q.

Module QbZt.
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
Import QaA QY QT QU QHc QZ QaE QcZU Qfx QcxO QiL Qass QaD QQ QJ Qac QGr QcZV Qhr QN QcA Qad Qau Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Theorem mutable_jset_writer {F}(s t:state 64 F)hp tx log tab key val ret field:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
aligned 3 hp ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n hp ->List.In field [16;48;64] ->leaf_table_slot s tx field tab ->owner_journal s tx log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached (function_body guestFn_jset) s(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_older_frame s en hp log /\ owner_journal en tx log.
Proof.
intros M H Fit Bound J Cap T K V Al0 Before TxFit Field Slot (Hist & num & Count & CapN & Targets) Run.
set(root:=function_body guestFn_jset);set(start:=s).
pose proof(reached_root root start)as At.
destruct(jset_before_publication_frame root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z & last & next & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
change(FLOOKUP(globals s)journal_key=Some(ValWord n))in N.
change(FLOOKUP(globals s)journal_key=Some(ValWord num))in Count.
rewrite Count in N;injection N as EqN;subst num.
destruct(jset_records_all_key_frames root start s t hp log n tab ret M H Fit ltac:(lia) J Cap Count T Al0 At Run)
as(top & other & _ & Reach & _ & _ & _ & _ & _ & Ph & Retained & Older & _).
pose proof(publication_unique s z other (proj1 M) Site Reach)as <-.
unfold heap_ptr_at in Ph;rewrite G,FLOOKUP_UPDATE in Ph;injection Ph as EqTop;subst top.
destruct(jset_publishes_catalog root start s t hp log n tab ret
(fun tb _=>exists off,List.In off[16;48;64] /\leaf_table_slot s tx off tb)
M H Fit ltac:(lia) J Cap Count T (ex_intro _ field(conj Field Slot)) Targets At Run)
as(_ & zz & _ & Reach2 & _ & _ & _ & _ & _ & _ & NewTargets).
pose proof(publication_unique s z zz (proj1 M) Site Reach2)as <-.
pose proof Count as N.
destruct(returning_sequence journal_increment (Seq journal_set_call(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z)in *.
assert(AtCall:reached root start journal_set_call u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_set_call _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _ (or_introl eq_refl)),(L _ (or_intror(or_introl eq_refl))),(L _ (or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached (function_body guestFn_jset) s(function_body guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|refine(conj D(conj B(conj Older _)))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
assert(Small:w2n n+1<dimword 64)by(change(journal_capacity)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia).
split.
- exact(owner_hist_at_entry s z en tx log hp next n Hist Count H Older D B
ltac:(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity) (proj1 Size) Before TxFit Retained eq_refl Small).
- exists(n+n2w 1)%w;split.
+ change(FLOOKUP(globals z |+(journal_key,ValWord(n+n2w 1)%w))journal_key=Some(ValWord(n+n2w 1)%w));rewrite FLOOKUP_UPDATE;reflexivity.
+ rewrite frame_slot_offset by lia;split;[lia|].
intros i Lt;destruct(NewTargets i Lt)as(tb & ky & val0 & Cell & K0 & V0 & off & I & Dom & Sl).
exists tb,ky,val0;refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split].
* assert(De:memaddrs en=memaddrs s)by exact D;rewrite De;exact Dom.
* change(gas_cell z tx off=Word tb).
assert(SmallOff:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
unfold gas_cell;rewrite Older;[exact Sl| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbZt.

Module QdA5.
Import QaH QaQ Qcp1 Qcys QPr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbI Qa3 Qas QdK QY QT QU QFE QZ QbU QaHo QaE QoG QiL QbzF QQ Qa2 Qyu QcBA Qbd ProtectedGlobal QbL QGr QaH QN Qam Qar QaJ Qad Qbe QaS Qb2 Qcbr QbV Qdp Qfl.
Import Qh6 QaX QAt Qy5 Qd4.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Section RuntimeMarks.
Context {F:Type}(bs tx log msg fence first:word 64).
Variable extra:word 64->N->Prop.
Lemma runtime_set_history (s t:state 64 F) (in_block:bool) row tab key value ret:
runtime_tables_owning s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->extra log journal_bytes ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owner_journal s tx log ->owner_journal t tx log.
Proof.
intros (hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Log Links BlockOnly Member Slot M T K V Fit Query Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Unique:List.NoDup(map table_address(old++fresh))).
{ rewrite map_app in ND;now apply NoDup_app_remove_r in ND. }
assert(Group:reusable_instance_group s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
pose proof Group as Full.
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Live:truncate_row s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(reusable_address_unique s hp hp item br Ready (proj1 Rb));
pose proof(proj2 Sb);change(gas_cell s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
assert(E:item=r)by(apply(reusable_address_unique s hp hp item r Ready (proj1 Tr));congruence).
now subst item. }
destruct(linked_ordered_insertion s t hp extra pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,extra b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).

intros (Hist & num & Count & Room & Targets).
assert(Check:globals_check journal_key (routine_keeps_global journal_key 16) (function_body guestFn_htab_set)=true)
by(vm_compute;reflexivity).
assert(Ct:FLOOKUP(globals t)journal_key=Some(ValWord num)).
{ rewrite(globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) _ Check s t _ (proj1 M) Run);exact Count. }
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off FitO;unfold gas_cell;apply(proj2 Tframe);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }

destruct(Range _ _ Log)as(_ & _ & LogEnd).
assert(Record:forall i off,w2n i<w2n num ->off+8<=32 ->
gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt FitO.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply(W _ _ _ Log);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros hp0 c H0 C0 off I.
unfold heap_ptr_at in H0,P;rewrite P in H0;injection H0 as <-.
rewrite Ct in C0;injection C0 as <-.
destruct(Hist hp num H Count off I)as(r & S & Tr & Away & Saved).
assert(Off:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
assert(KeyFrame:forall i o,w2n i<w2n num ->(o=0 \/o=8) ->
gas_cell t(journal_slot log i)o=gas_cell s(journal_slot log i)o).
{ intros i o Lt Case;apply Record;clear - Lt Case;lia. }
destruct(bool_decide(table_address item=table_address r))eqn:Match.
+ apply bool_decide_spec in Match.
assert(E:r=item)by(exact(reusable_address_unique s hp hp r item (proj1 Tr)(proj1 Live)(eq_sym Match))).
subst r;exists(replace_arrays item a);split;[rewrite Cells by exact Off;exact S|].
split;[exact New|split].
* intros b len b' len' [-> ->] Seg;apply(proj2(proj1 Kept (replace_arrays item a) ltac:(apply in_elt))
_ _ _ _ Log Seg).
* refine(retained_keys_transport s t log(w2n num)(w2n num)hp stop item(replace_arrays item a)
(N.le_refl _)eq_refl KeyFrame _ Saved).
intros ky Region;destruct Origin as[Same|Fresh].
-- rewrite Same;exact(journal_key_region_grow hp item ky stop Region (proj1 Span)).
-- exact(key_region_after_insertion t hp item ky stop a Fresh Region New (proj1 Span)).
+ assert(Ne:table_address item<>table_address r)by(intro E;assert(Bb:bool_decide(table_address item=table_address r)=true)by(now apply bool_decide_spec);congruence).
exists r;split;[rewrite Cells by exact Off;exact S|].
split;[|exact(conj Away(retained_keys_transport s t log(w2n num)(w2n num)hp stop r r
(N.le_refl _)eq_refl KeyFrame (fun k R=>journal_key_region_grow hp r k stop R (proj1 Span)) Saved))].
apply(widen_truncate_row t hp stop r (proj1 Span));apply(truncate_row_segments s t hp r Tr Dom Byte).
intros b len x Seg InX.
assert(Ij:List.In off[16;32;48;64;24;56])by(clear - I;destruct I as[<-|[<-|[<-|[]]]];cbn[List.In];tauto).
destruct(journal_row off Ij)as(spec & Mem & Eq).
destruct(row_binding_member s tx _ fresh spec Tx Mem)as(xs & q & ys & E & ((_ & Gq) & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite E;apply in_elt).
change(gas_cell s tx(record_offset spec)=Word(table_address q))in Gq;rewrite Eq in Gq.
assert(EqR:r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));congruence).
subst q;rewrite ListEq in InQ;apply in_app_iff in InQ.
apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact InX].
apply in_or_app;destruct InQ as[L|[E1|R]];[auto|subst r;congruence|auto].
- exists num;refine(conj Ct(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tb & ky & val & Cell & K0 & V0 & off & I & D & Sl).
exists tb,ky,val;rewrite !Record by (clear - Lt;lia).
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Cells;[exact Sl|clear - I;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End RuntimeMarks.
End QdA5.

Module Qa3r.
Import QdA5 QcT QaS.
Import Qbh.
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
Import QbN QY QHG QFE QZ QaE QoG QiL QGr QIk QN Qam Qar QaJ Qad QaS Qdp.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import QCo Qbk QaQ Qq7 QIe.

Import QaBX QaGY Qa2 QaD Qbe QGB QTx QoJ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QatD QbN9 Qke Qa9J QQ Qaf Qaa QU QaG Qbw.

Import QaGZ QbOa Qa2X QbI QkB QarL Qdh QaIa Qads QaX QIA Qa3.

Theorem mutable_set_rollback (s t:S)bs tx msg fence first owns log row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns log journal_bytes ->
List.In row tx_rows ->record_offset row<>32 ->
gas_cell s tx(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
owned_query (record_key_size row) owns key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Group Bs Tx Log Member Diff Slot M T K V Q Run (Links & J) St.
split.
- split.
+ exact(payment_runtime_set_by s t bs tx msg fence first owns false row dst key value ret
Group Bs Tx Links ltac:(discriminate) Member Slot M T K V (or_intror Q) Run).
+ exact(runtime_set_history bs tx log msg fence first owns s t false row dst key value ret
Group Bs Tx Log Links ltac:(discriminate) Member Slot M T K V (proj1 Q) (proj2 Q) Run J).
- refine(mark_keeps_untouched s t bs tx msg fence first owns (Some false) row dst key value ret
Group Member Diff Slot M T K V Run St _).
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns (Some false) row dst key value ret
Group Member Slot M T K V Run))as Keep.
pose proof Group as(hp & _ & _ & _ & _ & _ & _ & _ & Bound & _).
unfold gas_cell;apply(Keep tx 72 _ Tx).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qa3r.

Module QaKS.
Import Q1D.
Import QbZt Qa3r QCo QGB QTx QaoC Qbe QaD QoJ QaQ QGr.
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
Import Qaw Qit QavS Qby Qas QY QT QU Qd5 Qbn QZ QaE QQ Qab QcT QJ Qac QbL Qq7 QaGZ Qdw Q4L Qhg QaET Qhr Qam QaJ Qad QaS Qdp.
Open Scope N_scope.

Import alignment.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Theorem mutable_jset_rollback (s t:state 64 HostMemory.HostMemory)bs tx log msg fence first (owns:word 64->N->Prop) spec dst key val rv:
mapped s ->owns bs 80 ->owns tx 72 ->owns log journal_bytes ->creation_journal_names s log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
List.In(record_offset spec)[16;48;64] ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->runtime_tables_owning s bs tx msg fence first owns ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Ms OwnB OwnT Jown (J & Cap) Before After Member Off Slot Mut Query Tab K0 Value R Run (Links & J0) St.
pose proof R as(h & os & fs & ws0 & Ptr & Ah & Max & BL & TL & MF & Ff & Fh & Bs & Ts & _ & Tr & _ & _ & _ & Bounds).
destruct(row_binding_member s tx _ _ spec Tr Member)as(xs & q & ys & _ & (Dd & _) & _).
destruct(mutable_jset_writer s t h tx log dst key val rv (record_offset spec) Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)
J Cap Tab K0 Value Ah ltac:(lia) ltac:(lia) Mut (conj Dd Slot) J0 Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write & Je).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(reserved_tables_across_journal s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown
(Nm _ (or_introl eq_refl)) (Nm _ (or_intror(or_introl eq_refl))) Dom Byte Write)as Ren.
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 R Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown) _ _ Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Se:untouched_storage en tx fence).
{ refine(untouched_by_frame s en tx fence St _ Dom _).
- destruct St as((addr & _ & (_ & Field0) & _ & Low & High) & _).
intros tab Sl;rewrite Field0 in Sl;injection Sl as <-.
split;[rewrite <-Field0|split];unfold gas_cell;apply Write;
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia) Field (path_mapped _ _ _ _ Ms Visit) T K V Query Exec (conj L Je) Se)
as((Lf & Jf) & Sf).
split;[exact(conj(caller_table_links_frame fin t End Lf)(admission_journal_frame fin t tx log End Jf))|].
change(untouched_storage (state_frame t) tx fence);rewrite End.
exact Sf.
Qed.
End QaKS.

Module Qbdy.
Import Qby.
Import Qam3 Qap4 QSc Qabl.
Import QasE Qnq.
Import Qar.
Import Qak QQ Qbt Qbg.
Import Qae QdM Qaq.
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
Import Qav Qah QQ QG Qaf QJ Qan Qaa Qab Qad Qa4 Qak2 QaP Qap Qbo Q6z QRp Qoj QbC Qd2 Qc8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QcW QhR Qr6 QkW Qax QjX QanW Qu8 Qazm QpM Qwn Q0s Qc9 Qcx QhU QIm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaE9 Q18 QabB QZD QZi QKw QaQ QdI QCc Quf QEt Qzu QZ QgP Qfe QPD Qam QY QIe Qhz Qbj QaX Qli QI5 Qbd.

Theorem reserved_sponge_frame (start head entry t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp top:
mapped entry ->heap_ptr_at entry hp ->heap_ptr_at t top ->aligned 3 top ->
w2n hp<=w2n top ->w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals entry)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws") ->
memaddrs t=memaddrs entry ->be t=be entry ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a) ->
(forall a,w2n heap_limit<=w2n a ->memory t a=memory entry a) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
live entry ->live t /\(tx_rows_ready entry tx ->tx_rows_ready t tx).
Proof.

intros Me H Ht At Sp1 Sp2 Names World Dm Bm Low High Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live Old.
pose proof Old as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
pose proof Tb as(hq & a0 & b0 & Hq & Al & Cap & Grp).
pose proof(warm_heap_unique entry hq hp Hq H)as ->.
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split.
2:{ intros R;exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre R H Ht Sp1 ltac:(lia) Dm Bm (fun a Bound Hi=>Band a ltac:(lia) Hi)). }
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|lia]. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End Qbdy.

Module Qbt8.
Import Qas4 QSS QMb Qa7q Qaz Qfy Qaen QiL QaKS QaS.
Import QU.
Import Qby.
Import Qam3 Qap4 QSc Qabl.
Import QasE Qnq.
Import Qar.
Import Qak QQ Qbt Qbg.
Import Qae QdM Qaq.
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
Import Qav Qah QQ QG Qaf QJ Qan Qaa Qab Qad Qa4 Qak2 QaP Qap Qbo Q6z QRp Qoj QbC Qd2 Qc8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QcW QhR Qr6 QkW Qax QjX QanW Qu8 Qazm QpM Qwn Q0s Qc9 Qcx QhU QIm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaE9 Q18 QabB QZD QZi QKw QaQ QdI QCc Quf QEt Qzu QZ QgP Qfe QPD Qam QY QIe Qhz Qbj QaX Qli QI5 Qbd.


Import Qbdy QZr QDT QaB4 QcT QbI QkW Qah Qax Qhx QVY QG Qac.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")outside_state_init root=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reserved_code_hash (start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
heap_ptr_at s hp ->has_word s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->owns(block_key_address bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in
live owns s ->exists en fin,reached root s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")clen /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
live larger en /\owned_query 32 larger hp /\(tx_rows_ready s tx ->tx_rows_ready en tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_ & (Sc & _) & (hq & a0 & b0 & Hq & Al & Cap & _) & _) & _).
pose proof(warm_heap_unique _ hq hp Hq H)as ->.
destruct(receipt_hash_count s t hp clen _ _ _ ret Ms H Cap Clen (reached_set_code_workspace start s M Base Root) Run)
as(en & fin & Visit & Hh & Hc & Loc & Top & Span & AllNames & Dm & Bm & Keep & Eu & Back).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In] in I|-*;tauto).
pose proof(aligned_heap_next hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Ms) hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)
Names World Dm Bm (fun a Lo Hi=>Keep a Lo(or_introl Hi))
ltac:(intros a Up;apply Keep;[change(w2n sponge_frontier)with 2701132496;change(w2n heap_limit)with 2952790016 in Up;lia|right;lia])
Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid & Rows).
assert(Group:runtime_tables_owning en bs tx msg fence first larger).
{ refine(runtime_tables_with_block s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate (proj1 Span)(proj2 Span)
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns (block_key_address bs) (w2n pl)
ltac:(lia) A B KeyOwn Pre (proj1 Sc) H Top ltac:(lia) (Names _ (or_introl eq_refl))
(Names _ (or_intror(or_introl eq_refl))) Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt heap_limit);change(dimword 64)with 18446744073709551616 in *;lia).
split;[exact Fit|].
intros x(j & Jj & ->);exists hp,32;split;[right;auto|unfold contained_word].
rewrite(query_cell_address hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End Qbt8.

Module QboG.
Import Qa7q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ Qaf Qaa QQ QZ Qaq QqB Qay2 QDT Qcj Ql5 QbQ QU Qau QsQ QdL.
Import asm.
Import Q2d.
Import extra.
Import QYb QZj QaFx Qbk Qac QY Ql5 QU Qab Qae Qad QZ QaEq.
Import Parameters.
Import QaIL.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QkW Qah Qax.
 
Local Example updates_ws:keeps_key(strlit "ws")outside_state_init code_account_updates=true.
Proof. vm_compute;reflexivity. Qed.
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=set_code_updates.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->state_frame y=state_frame x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall k,List.In k [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->P x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem receipt_code_updates t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")ptr ->has_word s(strlit "code_len")n ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If code_cache_guard code_slice_install panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]code_account_updates).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall (u v:state 64 F) w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(seq_return_after g q s t ret Exit Run)as(u & Test & Rest).
pose proof(reached_root set_code_updates s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & V & NZ & Install)| ->];[|exact Ps].
assert(Site:reached root s code_slice_install s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run code_cache_guard code_slice_install panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp & H & Al & Max).
destruct(placed_code_slice_high s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back & Hi).
assert(HS:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(mapped_preserved _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp (reached_trans _ _ _ _ _ _ Site Visit) T K Val Slot
(Transfer s x _ _ M Fm ltac:(apply G;discriminate) ltac:(intros k [<-|[<-|[<-|[]]]];apply G;discriminate)(fun a0 A0=>Hi a0 ltac:(lia)) Ps) Ev). }
assert(Address:forall key,has_word s(strlit "addr")key ->has_word u(strlit "addr")key)
by(intros key K;unfold has_word;rewrite(frame_slot_sound(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound(strlit "h") g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args & p & ls & sh & val & z & last & A & Look & Site & Ev & Body & E & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Key:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as <-;reflexivity. }
pose proof(Account _ en z val (or_introl eq_refl) Site Key (Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:has_word c(strlit "h")hash)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,has_word s(strlit "addr")key ->has_word c(strlit "addr")key)
by(intros key K;unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp & Ptr & Al & Max).
destruct(receipt_account_count c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back & Hi).
eapply(Same fin);[exact(mapped_preserved _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v (or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _ (path_mapped _ _ _ _ M Body) Frame (proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1(path_mapped _ _ _ _ M Body)) updates_ws Visit)) Keys Hi Pc) Exec).
Qed.
End UpdatesHigh.
End QboG.

Module QbZu.
Import Qas4 QSS QMb Qa7q Qaz Qfy Qaen QiL QaKS QaS.
Import QU.
Import Qby.
Import Qam3 Qap4 QSc Qabl.
Import QasE Qnq.
Import Qar.
Import Qak QQ Qbt Qbg.
Import Qae QdM Qaq.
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
Import Qav Qah QQ QG Qaf QJ Qan Qaa Qab Qad Qa4 Qak2 QaP Qap Qbo Q6z QRp Qoj QbC Qd2 Qc8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QcW QhR Qr6 QkW Qax QjX QanW Qu8 Qazm QpM Qwn Q0s Qc9 Qcx QhU QIm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaE9 Q18 QabB QZD QZi QKw QaQ QdI QCc Quf QEt Qzu QZ QgP Qfe QPD Qam QY QIe Qhz Qbj QaX Qli QI5 Qbd.


Import Qbdy QZr QDT QaB4 QcT QbI QkW Qah Qax Qhx QVY QG Qac.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Import Qbt8 QboG Qhq Qbk.
Theorem reserved_set_code (start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
heap_ptr_at s hp ->has_word s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->owns(block_key_address bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in

has_word s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->
let Q:=fun x=>live larger x /\tx_rows_ready x tx in
(forall en x y v dst desc,reached root s set_code_updates en ->reached set_code_updates en(function_body guestFn_jset)x ->
owned_query 32 larger hp ->has_word x(strlit "t")dst ->has_word x(strlit "key")hp ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word dst ->Q x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
(forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->tx_rows_ready s tx ->(live owns t /\tx_rows_ready t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia) Sp Pl Bo Bt Mt Tw Old)
as(en & fin & Visit & Hh & Hc & Loc & Eu & Back & Jen & Words & Rows & TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback bs tx log fence).
set(Q:=fun y=>Q0 y /\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->state_frame y=state_frame x ->Q x ->Q y).
{ intros x y My E ((Jx & Rx) & TrackX).
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y (proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Fee St). }
split;[|change(tx_rows_ready(state_frame y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex
(or_introl Own) Ord Fr x y Mx (f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gts & _);exact Gts. }
assert(CodeEn:has_word en(strlit "code")ptr).
{ unfold has_word in *;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key K;unfold has_word in *;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y /\(Track x ->Track y)) ->Q y)
by(intros x y (_ & Tx) (Ly & Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(receipt_code_updates en Q tx ptr clen hp Men Same _ _
(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx (proj1 Qx) E))
(fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(reached_trans _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx) E))fin ret Ts Hh CodeEn Hc Eu (conj (conj Jen(Rows Rd))TrackEn)).
- intros x((((_ & _ & (h0 & a0 & b0 & H0 & Al0 & Cap0 & _) & _) & _) & _) & _);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx & Rx) & J0).
assert(Names:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm)
(proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World (table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a _=>table_older_words _ _ _ _ Fm a) High Fr (or_introl Pre) BsA ArrF BsW ltac:(lia) Sp Pl Bo Bt Mt Tw Jx)as(Jy & Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger
(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm))
(table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm)
(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a Bound _=>table_older_words _ _ _ _ Fm a Bound) L
(Nm _ (or_intror(or_intror(or_introl eq_refl)))) Fee St). }
destruct(Same fin t(mapped_preserved _ _ _ _ Run Ms)Back End)as((Lt & Rt) & Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(runtime_table_restriction t bs tx msg fence first larger owns (fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End QbZu.

Module QdA6.
Import QSc Qawk Q4L QaE9 Q0s QafL.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qu8 QcFY Qwn QdI Qep Qaq.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables (ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\index_message_separation u msg).


Theorem loop_journal_data (s t:S) hp top cnt:
mapped s ->heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
globals t=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord cnt) ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp top log ->
frame_record ev ->owns log journal_bytes ->creation_journal_bounds bs tx log bo arr floor ->
P s ->Scan t ->P t /\(tx_rows_ready s tx ->tx_rows_ready t tx).
Proof.
intros M Ptr Al Span Gl Dom Byte Write Fr Owned (BL & LB & BA & AT & AF)
((Sc & _) & Cache & (Storage & cap & Hcap & Account) & Link & (src & From & Src) & dst & To & Dst) St.
pose proof(proj1 Sc)as Tables.
pose proof Tables as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Fp & _).
pose proof(eq_trans(eq_sym H0)Ptr)as Eq0;injection Eq0 as ->.
pose proof(eq_trans(eq_sym Hcap)Ptr)as Ec;injection Ec as ->.
assert(After:heap_ptr_at t top)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Old:journal_older_frame s t hp log)by(intros a Ha;exact(Write a(or_introl Ha))).
split.
2:{ intros R;refine(tx_rows_ready_hole_below s t bs tx msg fence first owns log journal_bytes hp top Tables Owned ltac:(lia) ltac:(lia) R Ptr After (proj1 Span) Dom Byte _).
intros a Ha Hole;apply Old;lia. }
split;[exact St|split].
2:{ destruct(journal_keeps_creation_rows s t bs tx msg fence first owns hp log hp Tables Ptr Owned ltac:(lia) (N.le_refl _) Storage Account Ts Dom Byte Old)as(Empty & Ready).
split;[exact(conj Empty(ex_intro _ top(conj After(raise_account_row t tx hp top Ready(proj1 Span)))))|].
split.
- unfold gas_cell;rewrite Write;[exact Link| |];destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;
change(w2n hp<=w2n top<=scratchStart)in Span;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell s msg j).
{ intros j Hj;unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));split;[exists src|exists dst];auto. }
destruct Cache as((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
pose proof Live0 as(h & H & A & Max & Base & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Size & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a /\exists b len,R b len /\contained_word b len a /\
~(w2n log<=w2n a<w2n log+journal_bytes)).

pose proof(eq_trans(eq_sym H)Ptr)as Eh;injection Eh as ->.
assert(New:runtime_tables_owning t bs tx msg fence first R).
{ refine(reserved_tables_across_journal s t bs tx msg fence first hp top R log Full Ptr After Al Span BL ltac:(lia)(or_introl Owned) _ Ts Dom Byte Old).
rewrite Gl,!FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall a,watch a ->memory t a=memory s a).
{ intros a (_ & b & len & O & (Low & High) & Away);apply Old;[|exact Away].
destruct Full as(h1 & _ & _ & _ & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H1)Ptr)as Eq1;injection Eq1 as ->.
destruct(Bounds b len O);lia. }
pose proof(proj1 Span)as Grow;pose proof(proj2 Span)as Limit.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists (n2w 88),(w2n bs+80-88).
split;[right;left;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
assert(Cache:live_cache t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(cache_regions_frame s t hp top w item Ready Grow
ltac:(rewrite Gl,!FLOOKUP_UPDATE;reflexivity) Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low & _);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(instance_segment_after_header s hp item (proj2(proj2(proj2(proj2 Ready)))) b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold contained_word in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split.
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).
Qed.
End Transfer.
End QdA6.

Module QbBp.
Import QSc Qcpq.
Import Quf.
Import Qcpp QPq.
Import QaRP QaX3 QaUT.
Import QasE Qnq.
Import Qam3.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import Qajx Qahk QanW Q85 QEt QgP QPD Qaq QZ Qqy QbI QcT QaQj Qfe Qc1 QdI Qep.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).

Definition commit_layout (s:S):=Lay s /\Scan s owns /\authorization_tables s written second /\
forall a,(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a ->
memory s a=memory head a.

Theorem loop_account_layout (s t:S) row dst key value ret:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
List.In row tx_rows ->~List.In(record_offset row)[8;24;40;56] ->record_offset row<=64 ->
strong_transaction_target s row dst ->gas_cell s tx(record_offset row)=Word dst ->
owned_query (record_key_size row) owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
commit_layout s ->commit_layout t /\
((record_offset row=16 \/record_offset row=48) ->tx_rows_ready s tx ->tx_rows_ready t tx).
Proof.
intros M Fr Sub Pl Bo Link Member Off Size Linked Slot (Fit & Cover) T K V Run (L & (Sc & Ix) & Tb & Wt).
pose proof(join_reservations s bs tx msg fence first owns owns (proj1 Sc) (proj1 Sc))as Full.
destruct(tx_leaf_layout_scan_strong_s s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns owns row dst key value ret M L Ix Full Sub Member Off Size Linked Slot Fit Cover T K V Run)as(Lt & St & New & Stable & High & Warm0 & _ & Exp).
split.
2:{ intros Offs Rows.
refine(tx_rows_after_strong_set s t bs tx msg fence first owns row dst key value ret (proj1 Sc) Member Offs Slot M T K V Run Rows _ Exp).
intros i OffI;unfold gas_cell;apply(Stable tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto))).
destruct(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & Fp & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Keep:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O;exact(Stable b len a(or_introl O))).
assert(Warm:forall h r,heap_ptr_at s h ->reusable_instance_ready s h r ->gas_cell s msg 152=Word(table_address r) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a)
by(intros h r H Rr;exact(Warm0 h r 152 H Rr(or_introl eq_refl))).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
- destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
- apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
- apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply Mw;lia.
- inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_ & Sl) & _);change(gas_cell s msg 152=Word(table_address r))in Sl.
assert(E:tab=table_address r).
{ unfold gas_cell in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:instance_segments r(table_address r)88)by(left;auto).
pose proof(ready_segments_below s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply Mw;lia.
- apply Mw;lia.
Qed.
End Storage.
End QbBp.

Module QbE4.
Import Qdh.
Import QbBp Qbw8 Qbw7 QaTW Qhz Qarn Qfx.
Import Quf.
Import QavS.
Import QaRP QaX3 QaUT.
Import QasE Qnq.
Import Qam3.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import Qajx Qahk QanW Q85 QEt QgP QPD Qaq QZ Qqy QbI QcT QaQj Qfe Qc1 QdI Qep.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Theorem loop_journal_layout (s t:S) (next cnt:word 64):
mapped s ->frame_record ev ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->
owns log journal_bytes ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord cnt) ->
memaddrs t=memaddrs s ->be t=be s ->aligned 3 next=true ->
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n next /\w2n next<=w2n heap_limit /\journal_write_frame s t hp next log) ->
L s ->L t.
Proof.
intros Ms Fr Pre Ord OwnLog JLo JB BA AT ArrF PB MT TW G Dm Bm Al Grow (Lay & (Sc & Ix) & Tb & Wt).
assert(JHi:w2n log+journal_bytes<=w2n tx)by lia.
pose proof Tb as(hp & a0 & b0 & H & Alh & Cap & Grp).
destruct(Grow hp H)as(Lo1 & Hi1 & Write).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique_rd _ h1 hp H1 H)as E1;subst h1.
assert(Ht:heap_ptr_at t next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n log \/w2n log+journal_bytes<=w2n a) ->memory t a=memory s a).
{ intros a Hi Hole;apply Write;[left;exact Hi|lia]. }
assert(Span:w2n hp<=w2n next<=w2n heap_limit)by lia.
destruct(authorization_layout_hole_frame_sz_rd s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp next log journal_bytes
Lay Ix Ms H Ht Al Span
(fun old fresh warm _ _ _ G0 a C=>lookup_cells_avoid_hole_sz_rd s bs tx msg fence first hp log journal_bytes owns old fresh warm RT OwnLog JLo JHi H G0 a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm Band)as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).

split;[exact Lt|split;[exact(conj(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns _ RCt)Ixt)|split]].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n log+journal_bytes<=w2n a)by(intros ax Wax;lia).
exact(authorization_tables_frame s t written second hp next Tb H Ht Al Span Dm Bm(fun a Wa Ha=>Band a Ha(or_intror(Ab a Wa)))Ord).
- intros a Hit;rewrite<-(Wt a Hit).
pose proof(authorization_tables_floor s written second hp Tb H).
destruct(auth_band_cases start bs pl bo ev msg tab a Hit)as[W|(EndA & _)];[|apply Band;lia].
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Inside;apply Band;lia.
+ subst a;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n next<=scratchStart)in Hi1.
apply Write;[right|];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Storage.
End QbE4.

Module QbZv.
Import QdA6 QaQj QSc Qcpq Qhq.
Import QkK QVX.
Import QbE4 Qd5 Q1H.
Import Qdh.
Import QbBp Qbw8 Qbw7 QaTW Qhz Qarn Qfx.
Import Quf.
Import Qcpp QPq.
Import QaRP QaX3 QaUT.
Import QasE Qnq.
Import Qam3.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import Qajx Qahk QanW Q85 QEt QgP QPD Qaq QZ Qqy QbI QcT QaQj Qfe Qc1 QdI Qep.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).

Local Abbreviation row48:=(Build_record_table 48 32 32 8).
Local Abbreviation Qst:=(fun x=>live x /\tx_rows_ready x tx).
Lemma code_48_set (s t:S) dst key val ret:
mapped s ->(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
owned_query 32 owns key ->gas_cell s tx 48=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Qst s ->Qst t.
Proof.
intros M Sub Fr PB BT Link Q Slot T K V Run ((Ls & Data) & Rs).
pose proof Ls as(LayS & (Sc & Ix) & _).
assert(Tin:List.In row48 tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
assert(Off:~List.In(record_offset row48)[8;24;40;56])by(vm_compute;intuition discriminate).
pose proof(strong_target_of_rows s tx row48 dst Rs (or_intror eq_refl) Slot)as Strong.
pose proof(loop_account_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex s t row48 dst key val ret M Fr Sub PB BT Link Tin Off ltac:(cbn;lia) Strong Slot Q T K V Run Ls)as(Lt & NextRows).
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->runtime_tables_owning s bs tx msg fence first R ->
runtime_tables_owning t bs tx msg fence first R).
{ intros R Inc RT.
pose proof(join_reservations s bs tx msg fence first owns R (proj1 Sc) RT)as Full.
assert(QR:owned_query 32 R key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & O & Fit);exists b,len;exact(conj(Inc _ _ O)Fit)]. }
destruct(tx_leaf_layout_scan_strong_s s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns R row48 dst key val ret
M LayS Ix Full Sub Tin Off ltac:(cbn;lia) Strong Slot (proj1 Q) (proj2 QR) T K V Run)as(_ & _ & New & _).
exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror O) New). }
split;[split;[exact Lt|]|exact(NextRows (or_intror eq_refl) Rs)].
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t (Some false) row48 dst key val ret M Fr Sub Tin _ Slot T K V Run _ Data).
- split;discriminate.
- intros R Inc ((RT & _) & _);destruct Lt as(_ & ((_ & Cat) & Sep) & _).
exact(conj(conj(Post R Inc RT)Cat)Sep).
Qed.

Theorem loop_code_publish (root:prog 64)(entry s t:S) dst key val rv:
mapped entry ->reached root entry jset s ->
(forall b len,base b len ->owns b len) ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written+88<=w2n second ->gas_cell head msg 152=Word tab ->
creation_journal_names s log ->
owned_query 32 owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
gas_cell s tx 48=Word dst ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Qst s ->Qst t.
Proof.
intros M At Base Fr Geo PB MT TW Ord Link (J & Cap) Q Tab K0 Value Slot Run ((Init & Data) & Rows).
pose proof Geo as(Before & JB & BA & AT & FloorLo).
pose proof Init as(_ & (R & _) & _).
pose proof(proj1 R)as(h & os & fs & ws0 & H & _ & Max & BL & TL & MF & Ff & Fh & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer_frame root entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Field:gas_cell en tx 48=Word dst).
{ unfold gas_cell;rewrite Write;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,heap_ptr_at s q ->w2n q<=w2n top /\w2n top<=w2n heap_limit /\journal_write_frame s en q top log).
{ intros q Hq;rewrite(warm_heap_unique_rd _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(loop_journal_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply message_prefix_region) ltac:(lia) Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
destruct(loop_journal_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s en h top _ Ms H Al Span Names Dom Byte Write Fr Jown Geo Data (proj1(proj2 Mid)))as(MidData & Rnext).
destruct(code_48_set en fin dst key val v Me Base Fr PB ltac:(lia) Link Q Field T K V Exec (conj(conj Mid MidData)(Rnext Rows)))as(Last & Rd).
split;[|change(tx_rows_ready(state_frame t)tx);rewrite End;exact Rd].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second _ ev addresses Ex ltac:(apply Base;left;right;auto) Ord Fr fin t(mapped_preserved _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End) Last).
Qed.
End Storage.
End QbZv.

Module QbTD.
Import QaJ.
Import Qas4 QSS QMb Qa7q Qaz Qfy Qaen QiL QaKS QaS.
Import Q84 Qa7 Qa4 Qbn Qfe.
Import QbZu QbZv QaAg Qoj QaH7 Qay6 QuT QeM QaY Qd5 Qaw Qas Qhq QJ.
Import QU.
Import Qby.
Import Qam3 Qap4 QSc Qabl.
Import QasE Qnq.
Import Qar.
Import Qak QQ Qbt Qbg.
Import Qae QdM Qaq.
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
Import Qav Qah QQ QG Qaf QJ Qan Qaa Qab Qad Qa4 Qak2 QaP Qap Qbo Q6z QRp Qoj QbC Qd2 Qc8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QcW QhR Qr6 QkW Qax QjX QanW Qu8 Qazm QpM Qwn Q0s Qc9 Qcx QhU QIm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaE9 Q18 QabB QZD QZi QKw QaQ QdI QCc Quf QEt Qzu QZ QgP Qfe QPD Qam QY QIe Qhz Qbj QaX Qli QI5 Qbd.


Import Qbdy QZr QDT QaB4 QcT QbI QkW Qah Qax Qhx QVY QG Qac.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Import Qbt8 QboG Qhq Qbk.

Theorem authorization_code_site (start head call hs u t:S) (lower:N) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body call ->
reached deleg_body call valid_authority_body hs ->has_word hs(strlit "authority")key ->owned_query 20 owns key ->
lreach valid_authority_body hs q u ->calls_here q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->
let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->finish_or_error o ->lower<=clock t ->
frame_record child ->(forall a len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet endp a len ->owns a len) ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->gas_cell head msg 152=Word tab ->
(forall x,reached deleg_body call(function_body guestFn_jset)x ->creation_journal_names x log) ->
let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
(forall (R:word 64->N->Prop) p x y v,(forall a len,owns a len ->R a len) ->
(p=function_body guestFn_get_account \/p=function_body guestFn_modify_state_commit) ->
reached deleg_body call p x ->has_word x(strlit "addr")key ->owned_query 20 R key ->
evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
live R x ->tx_rows_ready x tx ->(live R y /\tx_rows_ready y tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->tx_rows_ready s tx ->(live owns t /\tx_rows_ready t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(reached_trans _ _ _ _ _ _ Hs(lreach_reached _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(delegation_set_code_entry call u q xs b ls rt (proj1 Mc) Ru Here Enter)as(-> & ptr & clen & Hcode & Hlen & _).
pose proof(valid_body_mutation_addr hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(quiet_call_finishes_as_return u t (strlit "set_code") xs _ ls rt o (proj1 Mu) ltac:(vm_compute;reflexivity) Enter Run Fin)as[ret ->].
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_ & _ & (hp & a0 & b0 & H & _) & _) & _).
pose proof Geo as(BL & LB & BA & AT & AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret
M Base (reached_trans _ _ _ _ _ _ Root At) H Hlen Run Fr ltac:(apply Sub;left;apply message_prefix_region) ltac:(apply Sub;left;left;apply active_key_region)
ltac:(lia) AF BsW Ord Sp Pl ltac:(lia) ltac:(lia) Mt Tw Hcode ltac:(apply Sub;left;right;auto) _ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first (fun a len=>owns a len \/(a=hp /\len=32))
row dst hp desc v (path_mapped _ _ _ _ (Mu:mapped s) (reached_trans _ _ _ _ _ _ Visit Rj))
_ _ _ (Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))
BL L _ _ Slot _ Q T K V (proj1(proj1(proj1(proj2(proj1 OldX))))) EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex
set_code_updates en x y dst hp desc v (path_mapped _ _ _ _ (Mu:mapped s) Visit) Rj _ Fr Geo Pl Mt Tw Ord Link
(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj))) Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh (X & RX) EvalX.
pose proof(reached_return_time _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step (fun a len=>owns a len \/(a=hp /\len=32)) p x y v (fun _ _ O=>or_introl O) Kind
(reached_trans _ _ _ _ _ _ At Hit)(Inh key Addr) _ EvalX ltac:(lia) X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a & len & O & Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End QbTD.

Module QbTE.
Import QSc Qawk.
Import QkK QVX.
Import QbE4 Qd5 Q1H.
Import Qdh.
Import QbBp Qbw8 Qbw7 QaTW Qhz Qarn Qfx.
Import Quf.
Import QavS.
Import QaRP QaX3 QaUT.
Import QasE Qnq.
Import Qam3.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import Qajx Qahk QanW Q85 QEt QgP QPD Qaq QZ Qqy QbI QcT QaQj Qfe Qc1 QdI Qep.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).
Lemma commit_layout_same s t:owns fence(w2n first-w2n fence) ->w2n written<=w2n second ->
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->L s ->L t.
Proof.
intros owned Ord M E D B A.
- destruct A as(Layout & Gr & Pair & Words).
pose proof Pair as(h & a & b & Ptr & Al & Max & _).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
split;[|split;[exact(registered_scan_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+ refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s t h h Ex Layout (proj2 Gr) M Ptr Top Al (conj (N.le_refl _) Max) _ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+ exact(authorization_tables_frame s t written second h h Pair Ptr Top Al ltac:(lia) D B (fun c _ _=>f_equal(fun m=>m c)Mem) ltac:(lia)).
+ intros;rewrite Mem;auto.

Qed.

Theorem loop_jset_layout (entry s t:S) key rv:
mapped entry ->reached commit entry jset s ->has_word entry(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->gas_cell head msg 152=Word tab ->
creation_journal_names s log ->
commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
L s ->L t /\(tx_rows_ready s tx ->tx_rows_ready t tx).
Proof.
intros M At Addr Q Base Fr (Before & JB & BA & AT & FloorLo) PB MT TW Ord Link (J & Cap) (Storage & hp & H & Account) Run Init.
pose proof Init as(_ & (R & _) & _).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
destruct(commit_jset_operands entry s tx (proj1 M) At Ts)as(dst & arg & val & _ & Slot & Tab & Key & Value).
pose proof(modify_state_commit_journal_key entry s key (proj1 M) Addr At)as K0.
change(has_word s(strlit "key")key)in K0;unfold has_word in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer_frame commit entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
destruct(journal_keeps_creation_rows s en bs tx msg fence first owns h log h (proj1 R) H Jown After
(N.le_refl _) Storage Account (Nm _ (or_intror(or_introl eq_refl)))Dom Byte (fun a Hi=>Write a(or_introl Hi)))as(Empty & Ready).
assert(TxWord:forall i,i<=64 ->gas_cell en tx i=gas_cell s tx i).
{ intros i Bound;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Field:gas_cell en tx 16=Word dst)by(now rewrite TxWord by lia).
assert(Strong:strong_transaction_target en modified_account_spec dst).
{ apply(creation_account_destination en tx h dst Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as <-;lia. }
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.

assert(Grow:forall q,heap_ptr_at s q ->w2n q<=w2n top /\w2n top<=w2n heap_limit /\journal_write_frame s en q top log).
{ intros q Hq;rewrite(warm_heap_unique_rd _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(loop_journal_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply message_prefix_region) Ord Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
pose proof(loop_account_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en fin modified_account_spec dst key val v Me Fr Base PB ltac:(lia) Link Member ltac:(vm_compute;intuition discriminate) ltac:(unfold modified_account_spec;cbn;lia) Strong Field Q T K V Exec Mid)as(Last & NextRows).
split.
2:{ intros Rs;change(tx_rows_ready(state_frame t)tx);rewrite End.
apply(NextRows (or_introl eq_refl)).
refine(tx_rows_ready_hole_below s en bs tx msg fence first owns log journal_bytes h top (proj1 R) Jown After ltac:(lia) Rs H Top (proj1 Span) Dom Byte _).
intros a Hi Hole;apply Write;lia. }
exact(commit_layout_same fin t ltac:(apply Base;left;right;auto) Ord (mapped_preserved _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End) Last).
Qed.
End Storage.
End QbTE.

Module QbZw.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qu8 QcFY Qwn QdI Qep Qaq.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables (ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\index_message_separation u msg).

Theorem loop_commit_data input ctxt s0 k lower (s t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start commit s ->lower<=clock t ->
creation_journal_names s log ->
mapped s ->has_word s(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
P s ->Scan t ->P t.
Proof.
intros D Init U Pair Root Time Names M Addr Q Sub Room Fr Bounds Run
((Sc & Ix) & Cache & Rows & Link & (src & From & Src) & dst & To & Dst) End.
assert(Reg:registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
destruct(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower commit s t key ret D Init U Pair Root Time (or_introl(conj eq_refl Names))
M Addr Q Owned Room Bounds Rows Run(conj Reg Cache))as(Next & _ & CT).
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _).
pose proof(w2n_lt h)as HL.
destruct Bounds as(BL & LB & BA & AT & AF).
destruct Names as(J & Cap).
set(watch:=fun a:word 64=>a=(ev+n2w 112)%w \/a=(msg+n2w 16)%w \/a=(msg+n2w 32)%w).
assert(Cover:forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len /\contained_word b len a).
{ intros a [->|Cases].
- left;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|].
unfold contained_word;destruct Cases as[->| ->];rewrite frame_slot_offset by lia;lia. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a Hit;destruct(Cover a Hit)as[H|_].
- change(2952790016<=w2n a)in H;change(w2n h<=2952790016)in Max;lia.
- destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n h<=2952790016)in Max.
destruct Hit as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(registered_regular_commit_cells s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Addr Q Sub Room Cover Away BL ltac:(lia) ltac:(lia) ltac:(lia) J Cap Reg Rows Run)as(_ & _ & Keep).
split;[exact End|split;[exact CT|]].
split;[exact Next|split;[unfold gas_cell;rewrite Keep by(now left);exact Link|]].
split;[exists src|exists dst];split;try assumption;unfold gas_cell;rewrite Keep by(right;auto);assumption.
Qed.
End Transfer.
End QbZw.

Module QbTF.
Import Qas4 QaKS Qaen QyY Qzy QaS.
Import QSc.
Import QbTE QbZw QEh QVX QkK QLk QPY Qwx QNK.
Import QbE4 Qd5 Q1H.
Import Qdh.
Import QbBp Qbw8 Qbw7 QaTW Qhz Qarn Qfx.
Import Quf.
Import QavS.
Import QaRP QaX3 QaUT.
Import QasE Qnq.
Import Qam3.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import Qajx Qahk QanW Q85 QEt QgP QPD Qaq QZ Qqy QbI QcT QaQj Qfe Qc1 QdI Qep.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_commit input ctxt s0 k lower (en t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start commit en ->lower<=clock t ->
creation_journal_names en log ->
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->
w2n msg+176<=w2n packet ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->gas_cell head msg 152=Word tab ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
live en ->live t /\(tx_rows_ready en tx ->tx_rows_ready t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run (Layout & Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence /\L x /\(tx_rows_ready en tx ->tx_rows_ready x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St & hp & H & A) & Ls & Ready & TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0 & B0 & L0 & Fee & St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z (proj1(proj1(proj1(proj2 Ls)))) Owned Eq Dom Byte Fee St0). }
2:{ exact(commit_layout_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq & Hq & Rq).
exists hq;split;[unfold heap_ptr_at;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0 & Sl & Ry).
exists r0;split;[unfold gas_cell;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(carried_storage_before s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(observed_commit_return en t IH ret Map Run _ Same _ (fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite<-Eq;exact My).
exact(Same x y Mx (f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C & Lu & ReadyU & Ju0).
destruct Kind as[->| ->].
2:{ pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm & _ & Bm & _);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) (proj1 Map) Visit)as Bind.
assert(Ju:creation_journal_names u log).
{ destruct Names as(J & Cap);split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(loop_jset_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv & KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A & B & L0 & Fee & St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands en u tx (proj1 Map) Visit Ts)as(dst & arg & val & _ & Slot & Tab & Arg & Value).
pose proof(modify_state_commit_journal_key en u key (proj1 Map) Key Visit)as K0.
change(has_word u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns modified_account_spec dst key val value
Mu _ _ _ Ju (proj1 Bounds) L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL & LB & BA & AT & AF).
refine(proj1(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base _ BL ltac:(lia) ltac:(lia) ltac:(lia)(proj1 Ju)(proj2 Ju) C Eval)).
destruct Lu as(_ & (Sc & _) & _).
destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }

pose proof(proj2(Final(mapped_preserved _ _ _ _ Run Map)))as(Lt & Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret
D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data (proj1(proj2 Lt))).
Qed.
End Storage.
End QbTF.

Module QbTG.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QU QZ QaL QajH QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbK Qae.
Import QN.
Import Qata.
Import Parameters.
Open Scope N_scope.


Local Abbreviation nonce_body:=(function_body guestFn_increment_nonce).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example nonce_shape:
nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.

Local Example nonce_callee_bindings:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:
has_word s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn [eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base [Word(x+y)%w](memaddrs s)(memory s) with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base [Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Below].
apply(misses_words_sound a base [Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:
has_word s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn [eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base [Word(x+y)%w](memaddrs s)(memory s) with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base [Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Ne].
apply(misses_words_sound a base [Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.

Import QaW QbP QaM.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key (preserves_key key 5) nonce_copy)
[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_increment_nonce_entry {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u v,state_frame v=state_frame u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->state_frame en=state_frame s ->(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,heap_ptr_at pre hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->
(forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite nonce_shape in Run.
destruct(returning_binding_state _ _ _ _ _ nonce_body s s t ret ltac:(rewrite <-nonce_shape;apply reached_root)Run)
as(vs & body & ls & rt & value & loaded & finish & Args & Lookup & ReadAt & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Arg:forall key,has_word s(strlit "addr")key ->has_word(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in LocalKey;rewrite LocalKey in Args;injection Args as <-.
destruct(QbP.unary_entry_value _ _ _ _ _ _ _ _ (proj1 nonce_callee_bindings) Lookup)as(w & E & Name & _).
injection E as <-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl
(Read _ _ _ ReadAt eq_refl Arg (Same s (set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp & Heap & Align & Cap).
destruct(returning_sequence nonce_copy (Seq nonce_store nonce_finish) before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied (strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)
Heap Align Cap Copy)as(Ptr & Fit & _ & Frame & HighCopy).
destruct(returning_sequence nonce_store nonce_finish copied finish ret eq_refl Suffix)
as(updated & Store & Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Store))as AtFinish.
destruct(returning_sequence nonce_commit (panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)
as(saved & CommitRun & End).
apply return_zero_state in End;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)
as(pc & ls' & rt' & v & last & Entry & Body & Exit & Bind).
pose proof Entry as(vs' & Args' & Lookup' & Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,has_word s(strlit "addr")key ->
has_word(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:has_word updated(strlit "addr")key).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I),
(framed_sound (strlit "addr") nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:has_word updated(strlit "a")hp).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn [nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names & Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_ & Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n heap_limit=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_ & Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & B & _).
assert(Updated:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold heap_ptr_at;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(full_globals_sound key _ (preserves_key_sound key 5) nonce_copy (Check key In)
before copied None (path_code _ _ (proj1 Map) _ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(state_frame saved=state_frame last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg
(Same updated (set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys High))Body).
Qed.

Theorem receipt_increment_nonce_high {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u v,state_frame v=state_frame u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,heap_ptr_at pre hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->
(forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
exact(receipt_increment_nonce_entry s t ret R Post Map Initial Same ReturnFrame
(fun en last v At _=>Read en last v At)Position Transfer Edit Run).
Qed.
End QbTG.

Module QbTH.
Import Qas4 QMb Qaen QiL.
Import QapC QSc Qabk QIe.
Import Qbk QbTG.
Import Qam3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu Qa4 Qay Qaap Qacs Q5t QjC Qqr Qnb Qat QJ QQ QeR QaQ QgP Qfe Qam QkK QdI Qep Qae Qad Qbj Qa2 QZ QU QbK Qab Qak QN QT QHA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qns Q4K Qbl Qag Qac QHC Qan QaY QaW Qah ProtectedGlobal Qab4 Qrn QaO QeM Q5V Qao.
Import Qb7 QbC Qfd Qsk.

Import QKg Q79 Qu8 Qapm Q54 Qam2 QG Qaq QY QZ Qbg QdM Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QanW Quf Q85 QVX QMa QEt.
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).


Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_nonce (s t:S) ret:
mapped s ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
frame_record ev ->owns fence(w2n first-w2n fence) ->
evaluate(function_body guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->
P s ->
(forall f, f=guestFn_get_account \/f=guestFn_modify_state_commit ->
forall en last v,reached(function_body guestFn_increment_nonce)s(function_body f)en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->P en ->
evaluate(function_body f,en)=(Some(panSem.Return v),last) ->P last /\(Track en ->Track last)) ->P t /\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm (Init0 & Rows0);split;[|exact(loop_rows_same ss tt tx Rows0 (f_equal fst E)(f_equal snd E) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }

set(R:=fun u:S=>mapped u ->P u /\(Track s ->Track u)).
assert(Lift:forall u v,state_frame v=state_frame u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu & Ju);split.
2:{ intros First;destruct(Ju First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v (proj1(proj1(proj1(proj2(proj1 Pu))))) Region
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(receipt_increment_nonce_high s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(mapped_preserved _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _ (or_introl eq_refl) en last v At Inh E0 Eval)as(E1 & J1).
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
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns (proj1 Gr) Region
Ptr Top (proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)
Dom B (fun a Bound _=>Keep a Bound) L0 (Nm _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\index_message_separation y msg).
{ exact(registered_scan_handler_field sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm0 & Mf & End & _).
pose proof(warm_heap_unique sub h0 h H0 Ptr)as Eq0;subst h0.
exact(tx_rows_ready_low sub y tx h top Rows0 Ptr Top (proj1 Grow) Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B (fun c Fit=>Keep c ltac:(lia))).
* exact(authorization_tables_frame sub y written second h top Pair Ptr Top Align Grow Dom B (fun c _ Fit=>Keep c ltac:(lia)) ltac:(lia)).
* pose proof(authorization_tables_floor sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+ split.
* refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub y bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo & Up & _);change(w2n ev+280<=2965299200)in Up.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _ (or_intror eq_refl) en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End QbTH.

Module Qbfx.
Import QaIa Qa3q Qads Qdh Qam QaS QbL.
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
Import QbN QY QHG QFE QZ QaE QoG QiL QGr QIk QN Qam Qar QaJ Qad QaS Qdp.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import QCo Qbk QaQ Qq7 QIe.

Import QaBX QaGY Qa2 QaD Qbe QGB QTx QoJ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_lookup (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->
lookup_kept e site bs tx msg owns ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->untouched_storage e tx fence ->
fee_links tx log site /\untouched_storage site tx fence.
Proof.
intros Group H Last Grow Bs Ts D B Low Read Below Key (Links & OldJournal) St.
pose proof Group as(h & old & fresh & warm & Layout).
pose proof Layout as(Ptr & _ & _ & BT & TF & FM & MF & FH & B0 & T0 & Block & Tr & Warm & Gr & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
pose proof(Read hp old fresh warm H Block Tr Warm Gr)as Rows.
split.
2:{ refine(untouched_by_frame e site tx fence St _ D (eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold gas_cell;apply Low;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(payment_cold_growth e site bs tx msg fence first hp top old fresh warm owns
Layout _ Last Grow (eq_trans Bs B0) (eq_trans Ts T0) D B Links).
intros a A;apply Rows.
destruct A as[X|[X|[X|(r & b & len & I & Seg & Cell)]]];[now left|now right;left|now right;right;left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|now split].
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(row_binding_member e tx _ _ spec Tr Tin)as(xs & q & ys & Eq & (Dom & Field) & _).
assert(Slot:leaf_table_slot e tx(record_offset spec)(table_address r))by(split;[exact Dom|now rewrite Off]).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(reusable_address_unique e hp hp q r Rq (proj1 T)).
rewrite(proj2 Slot)in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg In)).
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qbfx.

Module QbTI.
Import Qbfx Qas4 QaW QiL QaE Qah.
Import QapC QSc Qabk QIe.
Import QU.
Import Qbjv.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QRS Qbt QeR Qag Qab QQ QG Qaf QJ Qan Qaa.
Open Scope N_scope.

Import QHC Qjv Qbl Qce QN QT QaY QbC Qa4 QdM Qbg Qao.
Local Opaque evaluate guest_table guestAst.


Import Qoj QFF.

Import SourceSemantics Parameters.
Import Quf QYH Qafh QaeH QdI QkK Qep Qhx QxD Qbw QZ Qad Qae Qbg.

Import QuT Qa7 QEt QVX.

Import Q85 Qu8 Q54 Qam2 Qaq Qca.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qam3 Q84 Qay6 Qas0 QQc Qdy.

Import QblX Qa3q Qa8t Qke QqC Qah Qik Qc8 QaQ QdI Qa2 Qhq.
Theorem cache_authorization_setter (start head u t:S) ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns
q args body rt o initial key0 (watch:word 64->Prop) child addresses:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start authorizations_loop head ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->written<>second ->
lreach authorizations_loop head q u ->calls_here q(strlit "htab_set")args ->
QJ.entry_call u(strlit "htab_set")args body ls rt ->
let entry:=set_locals ls(dec_clock u) in
evaluate(body,entry)=(o,t) ->finish_or_error o ->
heap_ptr_at head initial ->w2n initial<=w2n heap_limit ->
has_word u(strlit "authority")key0 ->w2n fence<=w2n written ->
(forall c,watch c ->w2n c+8<=w2n written \/w2n heap_limit<=w2n c) ->
frame_record child ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses (fun b len=>b=key0 /\len=24) in
live entry /\tx_rows_ready entry tx ->cache_below entry written ->
(live t /\tx_rows_ready t tx) /\cache_below t written /\
(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Fields) & Rows0) Below.
pose proof(auth_setter_keeps_rows head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(authorization_setter_read_frame_x head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt & (Sct & Ixt) & Tbt & Kept & Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(lreach_reached _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qc8.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=function_body guestFn_htab_set)in Id;subst body.
destruct(setter_completed_return _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(setter_layout_globals _ t hp ret Me H Al Cap E)as(Gk & (stop & Ht & At & Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm & _ & Bm & _).
pose proof(authorization_tables_floor entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_ & _ & _ & _ & _ & _ & _ & Bs & Tx & _).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)
ltac:(lia) ltac:(lia) (fun a K=>Kept a(or_introl K)) Read Below (proj1 Sc) Cold Cache)as(Bt & Ct & Pt).
split.
2:{ split;[exact Bt|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns (proj1 Sc) H Ht (proj1 Span)
BG TG Dm Bm ltac:(intros;apply Kept;left;lia) Read L _ Fee St).
exact(full_globals_sound journal_key _ (preserves_key_sound journal_key 10)(function_body guestFn_htab_set)
ltac:(vm_compute;reflexivity) entry t _ (proj1 Me) E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(transfer_fields_lookup entry t bs tx msg fence first addresses hp stop child owns (proj1 Sc) H Ht (proj1 Span)
Dm Bm TG ltac:(intros;apply Kept;left;lia) Read _ Fields).
unfold gas_cell;apply Kept;right.
destruct Fr as(Lo & Hi & _);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbTI.

Module QbE5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QRM Qdw QaQ QMN Qaje QIA QcT Qaw Qbn Qas Qab QQ Qfd Qcs Qqm Qa2 QaJ Qa3 QaS QJ Qaf Qaa Qan QZ QU QN QT Qad Qam QaD Qag QeM Qao Qqr QdM.
Import QaeV Qsk Qg9 QbY Qax QqD.
Import Q8n QazG Q4K.
Import QeR.
Import Qjv.
Open Scope N_scope.

Import Qaxs Qaks Qid QjZ Qc8 Qas4 Qas0 Qfa.
Local Opaque evaluate guest_table guestAst.
Local Definition check_tail:=match function_body guestFn_validate_authorization_checks with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Definition code_family:=Eval vm_compute in grow_preparation 14 [strlit "get_code";strlit "is_valid_delegation"].
Local Definition code_member f:=existsb(fun k=>bool_decide(k=f))code_family.
Local Example tail_only_code:
forallb(excluded_entry foreign_code_set code_member)(functions guestAst)=true /\
excludes_site foreign_code_set code_member check_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma getter_mark_key {F} root(s u:state 64 F) field key:
extended_read_root root ->code s=guest_table ->has_word s(strlit "addr")key ->
reached root s(dispatch_set_call field)u ->has_word u(strlit "addr")key.
Proof.
intros Source C Addr Visit.
pose proof(excluded_reach _ _ (proj1 deploy_reads_only) root s _ _ C
ltac:(destruct Source as[->|[->|[->| ->]]];first [exact(proj2 deploy_reads_only)|vm_compute;reflexivity]) Visit)as Allowed.
refine(read_key_at_site root s key C ltac:(destruct Source as[->|[->|[->| ->]]];first [exact deploy_read_path|vm_compute;reflexivity]) Addr _ u Visit _).
destruct field;first [reflexivity|discriminate Allowed].
Qed.

Local Lemma reached_first_step {F} root(start:state 64 F) q u:reached root start q u ->
(q=root /\u=start) \/exists p1 s1,child_run root start p1 s1 /\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1 & s1 & S1 & R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|eapply reached_child;eassumption].
Qed.
Lemma validation_mark_key {F}(s u:state 64 F) field key:
code s=guest_table ->has_word s(strlit "authority")key ->field<>transaction_code ->
reached(function_body guestFn_validate_authorization_checks)s(dispatch_set_call field)u ->
has_word u(strlit "addr")key.
Proof.
intros C Auth Ne Visit.
change(reached(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]check_tail)s(dispatch_set_call field)u)in Visit.
destruct(reached_first_step _ _ _ _ Visit)as[[Bad _]|(p & x & Step & Rest)];[discriminate Bad|].
pose proof(path_code _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))as Cx.
inversion Step;subst;clear Step.
- assert(Lk:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
match goal with H:QJ.entry_call s _ _ _ _ _|-_=>
destruct(checked_scalar_call_argument s _ _ _ _ _ _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C H Lk eq_refl eq_refl)
as(a & -> & V & K)end.
cbn[eval lookup_kvar]in V;unfold has_word in Auth;rewrite Auth in V;injection V as <-.
exact(getter_mark_key _ _ _ field key (or_intror(or_introl eq_refl)) Cx K Rest).
- pose proof(excluded_reach _ _ (proj1 tail_only_code) _ _ _ _ Cx (proj2 tail_only_code) Rest)as E.
destruct field;first [discriminate E|contradiction].
Qed.

Definition loop_key_name f:=if decide(f=strlit "validate_authorization_checks")then strlit "authority" else strlit "addr".

Theorem authorization_mark_key {F}(s u:state 64 F)f field:
writer_nowarm f=true ->List.In f loop_readers ->code s=guest_table ->
reached(bodyof f)s(dispatch_set_call field)u ->field<>transaction_code ->
f<>strlit "get_code" /\forall key,has_word s(loop_key_name f)key ->has_word u(strlit "addr")key.
Proof.
intros W Read C Visit Ne.
unfold loop_readers in Read;cbn[map List.In]in Read.
destruct Read as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- discriminate W.
- split;[discriminate|intros key A;exact(validation_mark_key s u field key C A Ne Visit)].
- split;[discriminate|intros key A;exact(getter_mark_key (function_body guestFn_account_exists)s u field key
(or_intror(or_intror(or_intror eq_refl))) C A Visit)].
- split;[discriminate|intros key A;exact(getter_mark_key (function_body guestFn_get_pre_state_account)s u field key
(or_intror(or_intror(or_introl eq_refl))) C A Visit)].
- pose proof(excluded_reach _ _ (proj1 code_set_sites_checked) _ _ _ _ C (proj2 code_set_sites_checked) Visit)as E.
destruct field;first [discriminate E|contradiction].
Qed.


Import Qc1.
End QbE5.

Module QbOb.
Import QFF QIl Qa7 Qbg QuT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QRM Qdw QaQ QMN Qaje QIA QcT Qaw Qbn Qas Qab QQ Qfd Qcs Qqm Qa2 QaJ Qa3 QaS QJ Qaf Qaa Qan QZ QU QN QT Qad Qam QaD Qag QeM Qao Qqr QdM.
Import QaeV Qsk Qg9 QbY Qax QqD.
Import Q8n QazG Q4K.
Import QeR.
Import Qjv.
Open Scope N_scope.

Import Qaxs Qaks Qid QjZ Qc8 Qas4 Qas0 Qfa.
Local Opaque evaluate guest_table guestAst.

Import QbE5 QjZ Qdy QIm QaKN Qhq Qbt.
Local Example loop_authority_arguments:
allcalls(strlit "account_exists")authorizations_loop=[[Var Local(strlit "authority")]] /\
allcalls(strlit "get_pre_state_account")authorizations_loop=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
End QbOb.

Module QblZ.
Import QapC QSc Qabl.
Import QasE Qnq.
Import Qar.
Import Qak QQ Qbt Qbg.
Import Qae QdM Qaq.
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
Import Qav Qah QQ QG Qaf QJ Qan Qaa Qab Qad Qa4 Qak2 QaP Qap Qbo Q6z QRp Qoj QbC Qd2 Qc8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QcW QhR Qr6 QkW Qax QjX QanW Qu8 Qazm QpM Qwn Q0s Qc9 Qcx QhU QIm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaE9 Q18 QabB QZD QZi QKw QaQ QdI QCc Quf QEt Qzu QZ QgP Qfe QPD Qam QY QIe Qhz Qbj QaX Qli QI5 Qbd.
Theorem cache_recovery_step input ctxt s0 k(head x t:S) site (child:word 64)args b ls rt o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->finish_or_error o ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in
live entry /\tx_rows_ready entry tx ->live t /\tx_rows_ready t tx.
Proof.
intros D start G Here Enter entry Run Fin Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(finish_resumes o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(authorization_layout_band_frame entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia) Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|exact DigA|lia]. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia| |exact Hi].
intros d Hd;pose proof(warm_heap_unique _ digits d Hp Hd)as ->;lia. }
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End QblZ.

Module QbTJ.
Import QapC QSc Qabl.
Import Qam3 Qap4.
Import QasE Qnq.
Import QblZ QaDc Q52 Qabz QRp QcT QaQ.
Import Qar.
Import Qak QQ Qbt Qbg.
Import Qae QdM Qaq.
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
Import Qav Qah QQ QG Qaf QJ Qan Qaa Qab Qad Qa4 Qak2 QaP Qap Qbo Q6z QRp Qoj QbC Qd2 Qc8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QcW QhR Qr6 QkW Qax QjX QanW Qu8 Qazm QpM Qwn Q0s Qc9 Qcx QhU QIm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaE9 Q18 QabB QZD QZi QKw QaQ QdI QCc Quf QEt Qzu QZ QgP Qfe QPD Qam QY QIe Qhz Qbj QaX Qli QI5 Qbd.
Theorem cache_authority_seed input ctxt s0 k(head x t:S) site (child:word 64)args b ls rt rv
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),t) ->rv<>ValWord(n2w 0) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in
live entry /\tx_rows_ready entry tx ->exists key,heap_ptr_at entry key /\rv=ValWord key /\reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child owns (fun p len=>p=key /\len=24) t /\
tx_rows_ready t tx /\runtime_tables_owning t bs tx msg fence first(with_authority owns key) /\
owned_query 20 (with_authority owns key) key.
Proof.
intros D start G Here Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Seed.
pose proof(cache_recovery_step input ctxt s0 k head x t site child args b ls rt _ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run I Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw Seed)as (Final & RowsT).
destruct Seed as[Seed Rows0].
pose proof Seed as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & oldb & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt _ hp D G Here Enter Run I H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp (Some(panSem.Return rv))(proj1 Me)BaseE H SrcHp Al Cap Run (finish_resumes (Some(panSem.Return rv)) I))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t _ (proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }

destruct(successful_authority_at_entry_heap entry t hp rv Me H Al Cap Run Nz)as(Erv & Hz & B1 & B2).
pose proof(warm_heap_unique _ top(heap_next hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(successful_authority_region start entry t rv M(declaration_base _ _ _ D)Re Run Nz)as(gate & key2 & _ & Ek & _ & _ & _ & _ & _ & Words).
rewrite Erv in Ek;injection Ek as <-.
assert(Ex:authorization_regions_at written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp).
{ apply(authorization_layout_with_query written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp Lay).
intros h row Ph Ready _ b0 len Seg.
rewrite(warm_heap_unique entry h hp Ph H)in Ready.
destruct(instance_span entry hp row b0 len Ready Seg)as(_ & Le);unfold segment_apart;right;exact Le. }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Ex Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & _).
exists hp;split;[exact H|split;[exact Erv|split;[exact(conj(conj Lt(proj2(proj1 Final)))(proj2 Final))|split;[exact RowsT|split]]]].
- exact(runtime_tables_with_key entry t bs tx msg fence first hp _ owns RT Pre H Hz At B1 B2
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi)).
- split;[pose proof(w2n_lt top);lia|].
intros a A;exists hp,24;split;[right;auto|exact(Words a A)].
Qed.
End QbTJ.

Module QbTK.
Import Qas4 QblY QaMd Qaen Qfy Qaz QaS QaJ.
Import QapC QSc Qabl.
Import QasE Qnq.
Import Qam3 Qhq.
Import Qbn QU Qan.
Import QblZ QaDc Q52 Qabz QRp QcT QaQ.
Import Qar.
Import Qak QQ Qbt Qbg.
Import Qae QdM Qaq.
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
Import Qav Qah QQ QG Qaf QJ Qan Qaa Qab Qad Qa4 Qak2 QaP Qap Qbo Q6z QRp Qoj QbC Qd2 Qc8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QcW QhR Qr6 QkW Qax QjX QanW Qu8 Qazm QpM Qwn Q0s Qc9 Qcx QhU QIm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaE9 Q18 QabB QZD QZi QKw QaQ QdI QCc Quf QEt Qzu QZ QgP Qfe QPD Qam QY QIe Qhz Qbj QaX Qli QI5 Qbd.

Import QQc QbTJ QIl QadN QaA Qyi QjZ QboF Qaw Qas Qsk Qcs Qfd.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start capture_authority x ->
QJ.entry_call x(strlit "recover_authority")[auth_arg]b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in

(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
w2n written+88<=w2n second ->gas_cell head msg 152=Word tab ->gas_cell head tab 72=Word(n2w 0) ->
gas_cell head child 168=Word tab ->
let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->
let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->finish_or_error o ->
live x /\tx_rows_ready x tx ->exists key,rv=ValWord key /\
reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first (with_authority owns key) written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child owns (fun p len=>p=key /\len=24) t /\tx_rows_ready t tx /\owned_query 20 (with_authority owns key) key /\
(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin (Old & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:calls_here capture_authority(strlit "recover_authority")[auth_arg])by(destruct selection_ast as(_ & _ & ->& _);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->memory_globals y=memory_globals s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z capture_authority child [auth_arg] b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab
D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw (conj (Same x entry Mx eq_refl eq_refl eq_refl Old) Rows0))
as(key & Ptr & Erv & Recovered & RowsZ & RT & Q).
set(watch:=(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a)).
set(Ex:=fun (p:word 64)(len:N)=>p=key /\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call (mapped_preserved _ _ _ _ Run Mx) eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(mapped_preserved _ _ _ _ Run Mx).
destruct(checked_scalar_call_argument u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc) En warm_address_lookup eq_refl eq_refl)
as(arg & -> & A & K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as <-.
destruct(warm_finish_returns call t o(proj1 Mc)Eval Fin)as(ret & ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>returning_sequence _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid & SetRun & EndRun).
destruct(dispatch_set_exit warm_addresses call mid None (proj1 Mc) SetRun I)as(pb & ll & rr & v & fin & Callee & Body & ->).
destruct(account_setter_entry call warm_addresses pb ll rr (proj1 Mc) Callee)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
change(has_word call(strlit "addr")actual)in Actual;fold call in K;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call child 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1 Seed)))) by(right;left;left;reflexivity);exact TabHead. }
change(gas_cell call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:runtime_tables_owning sub bs tx msg fence first(with_authority owns key)).
{ pose proof RT as(hz & _ & _ & _ & Hz & Az & Lz & _).
destruct(runtime_group_snapshot z bs tx msg fence first hz _ RT Hz)as(os & fs & wm & _ & _ & _ & _ & Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=with_authority owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R
(Transport call sub Mc eq_refl eq_refl eq_refl Seed) Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex
sub fin key (n2w 1) v R Mc Fr (fun b0 len H=>Inc b0 len(Sub b0 len H)) Pl Bt Link Free Full Q Dst Key Val Body (conj Init RowsZ))as (Final & RowsF).
pose proof(mapped_preserved _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm & _ & Bm & _).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex
(Inc _ _ Own) Order Fr fin t Mf (read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl (set_locals(locals call)fin) t _ (proj1 Mf)EndRun) Dm Bm Final). }
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl (set_locals(locals call)fin) t _ (proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(loop_rows_same fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback bs tx log fence entry).
{ destruct Track as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry (proj1(proj1(proj1(proj2 Old)))) Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z capture_authority [auth_arg] b ls rt (Some(panSem.Return rv)) bs pl tx log msg fence first written second owns
D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region) Dig Sp Pl Group
(proj1(proj2(proj2(proj1 LiveE)))) InitJ)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT (Inc _ _ Own) eq_refl eq_refl eq_refl Fee St)as(Fs & Ss).
assert(MsgSlot:gas_cell sub msg 152=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1 Init)))) by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None (Build_record_table 152 20 24 4) tab key (n2w 1) v
Full ltac:(now left) I MsgSlot Mc Dst Key Val Body
ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own) I
ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)
ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)
Fs Ss)as(Ff & Sf).
exact(same_journal bs msg tx log fence first R L fin t (proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own) Read Dm Bm Ff Sf).
Qed.
End QbTK.

Module QdA7.
Import QSS QMb QCo QGB QaE QiL Qe4.
Import QapC QSc Qabk Qabl Qawk.
Import Qap4.
Import QasE Qnq.
Import Qam3.
Import QIm QPD.
Import QaW Qav Qak Q18.
Import QeO Qag Qkn Qd7.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaBb QaY Qwo QbS Qav Q8n QRM QMT QgP Qdw QT QG QQ QJ Qaf Qab Qad QfO Qam Qas Qaw Qbn.
Open Scope N_scope.

Import SourceSemantics.
Import Q2q Qacz Qb7 Qai QdJ Qap QaQ Qfs Qcc Qe4 Qfk Qaa Qan QbC QU Qae QbN.
Import panProps.

Import QadI Qak Qhq.
Import finite_map.
Import string.
Import mlstring.
Import Qbd QxB Q2P QcT QoJ Qcz Qbk.
Import panLang.
Import Qjv QKg Q4K QHC QeR Qbt.
Import QafL QPY QLk Qar QaX.
Local Opaque evaluate guest_table guestAst.

Import Q1n QPY Q1H Qapn.

Import Qu8 Qwn Qazm Qakw QaWp Qa6 Qfa Qabd Q4r Qet Qd2 Qaq Qae Q0s QafL QdJ.
Import QaE9 Q18 QabB QZD QZi QKw QaQ QdI QCc QZ QgP Qfe QPD Qam QY QIe Qhz Qbj QaX Qli QI5 Qbd.

Import QanW QP5 Qzu QFF Quf QEt Qas4.
Local Example tail_names_checked:
List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_witness input ctxt s0 k lower (head after depth entry t:S) (child:word 64) r
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached QG.entry_call start process_child_tail after ->opened_child_layout after child ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
reached depth_prepare depth after_block_read entry ->
evaluate(after_block_read,entry)=(r,t) ->launch_flow r ->lower<=clock t ->
owns(n2w 88)(w2n bs+80-88) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
live entry /\tx_rows_ready entry tx ->(live t /\tx_rows_ready t tx) /\
(owns (block_key_address bs) 64 ->w2n bs+80<=w2n(block_key_address bs) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fee_links tx log entry ->untouched_storage entry tx fence ->
fee_links tx log t /\untouched_storage t tx fence).
Proof.
intros D start U Pa Origin Root (Fr & _ & rec0 & Cur & Ahead) At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(witness_flow_return entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & NibEarly).
assert(Order:input_nibble_order start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry w D Origin
(reached_trans _ _ _ _ _ _ At Rel) Order)as(nib & Bound & Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry pl D Origin
(reached_trans _ _ _ _ _ _ At Rel) Npl)as(nib1 & Name1 & GapPl).
rewrite Bound in Name1;injection Name1 as <-.
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & a & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(account_witness_registered_owned input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns
Pre D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Ht & Atop & Sp2 & _).
destruct(returning_marked_heap_floor after_block_read entry t (w2n hp) v Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Ht;rewrite Ht in Hn;injection Hn as <-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(full_globals_sound key _(preserves_key_sound key 14)after_block_read Check entry t _ Code Run). }
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (after_block_read,entry) Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(witness_word_kept entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qah.entry_ok journal_key ws_member)(functions guestAst)=true /\
keeps_key journal_key ws_member after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns (block_key_address bs) (w2n pl)
ltac:(lia) BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm (fun a Lw Hi _=>Band a Lw Hi) LogTx
(run_keeps_key _ _ (proj1 Check)(after_block_read,entry) Code (proj2 Check) _ _ Run) Fee St);
apply Names;cbn;tauto. }
destruct(reached_depth_record_order _ depth (proj1 M) To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(depth_witness_order depth entry _ (path_code _ _ (proj1 M) _ _ To)Order0 Rel)as(fp & sp & Fp & Spp & Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(reached_witness_high_cell input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia) H Cap Spp ltac:(lia) U Pa Cut Bound ltac:(lia) Run). }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht Atop(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) ltac:(lia) BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia) Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry a D Origin
(reached_trans _ _ _ _ _ _ At Rel) NibA)as(na & Na & GapA).
rewrite Bound in Na;injection Na as <-;apply Keep;lia. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(SameJ:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End QdA7.

Module QbTL.
Import QCo QGB QMb Qaen QaE QiL Qaz.
Import QSS.
Import QapC QSc Qabk Qabl Qawk.
Import QbI2.
Import QasE Qnq.
Import Qam3.
Import Qah.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QaS Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qaq Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QaCd QanW Qas4 QaxQ Quf QEt QIe Qhz QMa QPD QVX Qoj QIm.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex u /\tx_rows_ready u tx).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Theorem authorization_key_write (s t:S):
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(block_key_address bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around (((Lay & (Sc & Ix) & Tb & Wt) & Seed) & Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.

pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(block_key_address bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
assert(Hi:w2n(block_key_address bs)+64<=w2n tx)by lia.
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k _;rewrite Gl;reflexivity).
destruct(authorization_layout_hole_frame_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(block_key_address bs)
Lay Ix Me H Ht Al(conj(N.le_refl _)Cap)
(fun old fresh warm _ _ _ G a C=>lookup_cells_avoid_hole s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt & Ixt).
split;[|exact(tx_rows_ready_hole_below s t bs tx msg fence first owns (block_key_address bs) 64 hp hp RT OwnKb Hi ltac:(lia) Rows0 H Ht (N.le_refl _) Dm Bm (fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(authorization_tables_frame s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(authorization_tables_floor s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a;right;destruct Fr as(Low & High & _);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_set_sites lower (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall tab xs u p loc sh o t,reached body call (dispatch_set_call tab) u ->
calls_here (dispatch_set_call tab) (strlit "htab_set") xs ->
QJ.entry_call u (strlit "htab_set") xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Theorem loop_key_sites lower (origin:S) body call:
mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(block_key_address bs)) ->
reached deleg_body origin body call ->mapped call ->
frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(block_key_address bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
loop_set_sites lower body call ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab (Read & SetRow).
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
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (proj1 M0) (eq_refl:keeps_key sk_key after_init_name deleg_body=true)
(reached_trans _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args p ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range en z (block_key_address bs) v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:heap_ptr_at z h)by(unfold heap_ptr_at;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns (block_key_address bs) 0 (N.le_0_l _) BsKey KeyLog
_ _ (proj1(proj1(proj1(proj2(proj1 Seed))))) Ptr Top (N.le_refl _) ltac:(now rewrite G) ltac:(now rewrite G)
Dom B _ Before ltac:(now rewrite G) Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply message_prefix_region.
- intros;apply W;lia.
Qed.
End Storage.
End QbTL.

Module QbTM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa4 QZZ Qrq Qk9 Qtt QmU QHg Qan QdM Qcm QbK QCw QI2 Qps Qca Qbz Qav Qqk QkK QdI Qep Qvg QaH QgZ Qdw Qhg QaQ QBS Q9r QgP Qaw Qas QfO Qfe Qam Qet Qdd QiQ Qbk Qad QY QZ Qae QQn QAE QgK Qaj1 QfA Qcn QaL Qd2 Qaa Qac Qag QaY QJ Qaf QG QQ QN QT Qab QaR QeO QU Qak Qai Qbg Qbs Qdx ProtectedGlobal QaW.
Import Qt8 Q7d Qalo QAf.
Import QxX.
Import Qaka Qak0 Qfd Qsk Q2q QdJ Qap Qh4 Qb7 Qxf Qaz QKg QaK Qap3 QalH QKh Qzu QhK Qao Qfa Qns Quc QCe QCf.
Import Q6T QPD QapO Qabd Qapu Qapv QanE QaeT QHA Qbt QEX QagJ Qak1 QakB QEy Qpl QaeV Qbn.
Import Qaq QFF QxD QVw QMa Qoj Qbw Qhx Qh7 QbC Qc7.
Import QIm Q85 Quf QYH.
Import QvJ Qbo Qah.
Import QEt.
Import Qap4 QaDg.
Import QoJ.
Import QSc Qabk Qabl QaAQ QaGC QaFD.
Open Scope N_scope.

 
Lemma authorization_fee_apart_rd frame msg tab pl bo a i:
frame_record frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->
wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->
List.In i [64;72;184;192] ->a<>(frame+n2w i)%w.
Proof.
intros (Lo & Hi & Al) Pl Bo Msg Tab At I EQ;apply(f_equal w2n)in EQ.
change(w2n frame+280<=2965299200)in Hi.
assert(Small:i<=192 /\i<>168)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];split;lia).
rewrite(frame_slot_offset frame i)in EQ by(change(dimword 64)with 18446744073709551616;lia).
destruct At as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
1:destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in EQ by(unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia.
1:destruct Inside;lia.
all:subst a;rewrite frame_slot_offset in EQ by(unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem authorization_fee_invocation_rd {F}{Ex:word 64->N->Prop}(x head t:state 64 F) f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab:
let bytes:=w2n packet_end-w2n packet in
let layout:=fun s=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex in
let call:=set_locals ls(dec_clock x)in
let live:=fun u=> (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg) /\
authorization_tables u written second /\forall a,wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->memory u a=memory head a in
mapped x ->active_child x frame ->frame_record frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->fee_entry f=true ->QJ.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->layout call /\live call ->layout t /\live t.
Proof.
intros bytes layout call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run (Layout & Gr & Pair & Words).
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _).
pose proof(dispatch_fee_names x t _ _ _ _ _ _ (proj1 M) Fee Enter Run)as G.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i [64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(run_memory_cell body call a (proj1 M)(separated_fee_writes x _ _ _ _ _ frame a (proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbo.checked_callee _ _ _ _ _ _ (proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns call t hp hp _ Layout (proj2 Gr) M Ptr Top A (conj(N.le_refl _)Cap) _ D B Low).
intros k InK;exact(G k(or_intror InK)).
- exact(registered_scan_message_field call t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48
ltac:(lia) ltac:(lia) ltac:(lia) M (proj1 Gr)(proj2 Gr) Own Ptr Top A (conj(N.le_refl _)Cap)
(fun k InK=>G k(or_intror InK)) D B (fun a Bound _=>Low a Bound)).
- split;[exact(authorization_tables_frame call t written second hp hp Pair Ptr Top A (conj(N.le_refl _)Cap)D B (fun a _ H=>Low a H)Order)|].
intros a At;rewrite <- (Words a At);apply Word;intros i;exact(authorization_fee_apart_rd _ _ _ _ _ _ _ Fr Pl Bo Msg Tab At).
Qed.
End QbTM.

Module QbTN.
Import QSS QMb QCo QGB QaE QiL Qe4.
Import QapC QSc Qabk QIe.
Import QbTM.
Import QasE Qnq.
Import Qam3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa4 QZZ Qrq Qk9 Qtt QmU QHg Qan QdM Qcm QbK QCw QI2 Qps Qca Qbz Qav Qqk QkK QdI Qep Qvg QaH QgZ Qdw Qhg QaQ QBS Q9r QgP Qaw Qbn Qas QfO Qfe Qam Qet Qdd QiQ Qbk Qad QY QZ Qae QQn QAE QgK Qh7 Qaj1 QfA QaK Qcn QaL Qd2 Qaa Qac Qag QaY QJ Qaf QG QQ QN QT Qab QaR QeO QU Qak Qai Qbg Qbs Qdx ProtectedGlobal Qah QaW.
Import Qt8 Q7d Qalo QAf.
Import QxX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qaka Qak0 Qfd Qsk Q2q QdJ Qap Qh4 Qb7 Qxf Qaz QKg QaK Qap3 QalH QKh Qzu QhK Qao Qfa Qns Quc QCe QCf.
Import Q6T QPD QapO Qabd Qapu Qapv QanE QaeT QHA Qbt QEX QagJ Qak1 QakB QEy Qpl QaeV Qbn.
Import Qaq QFF QxD QVw QMa Qoj Qbw Qhx Qh7 QbC Qc7.

Import QIm Q85 Quf QYH.

Import QvJ Qbo Qah.

Import QanW Qu8 Qam2 Q54 Qaiy Qbl Qhl.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qhl.global_env F (arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd (arithmetic_reader_sound 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check (arithmetic_reader 12) b=true).
{ unfold fee_entry in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "charge_state_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.



Lemma cache_loop_fee (x head t:S) f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses (Ex:word 64->N->Prop):
let call:=set_locals ls(dec_clock x)in
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a) frame addresses Ex in
mapped x ->active_child x frame ->frame_record frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->fee_entry f=true ->QJ.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->live call /\tx_rows_ready call tx ->(live t /\tx_rows_ready t tx) /\
(w2n log+journal_bytes<=w2n tx ->fee_links tx log call ->untouched_storage call tx fence ->
fee_links tx log t /\untouched_storage t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run ((Inv & Gr & (Cold & Cache) & Fields) & Rows0).
destruct Inv as(Lay & Scan & Tabs & Watch).
assert(Old:forall a,wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->memory call a=memory head a).
{ intros a [L|R];apply Watch;[left;now left|now right]. }
pose proof(authorization_fee_invocation_rd x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab
M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run (conj Lay(conj Scan(conj Tabs Old))))as After.

pose proof Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r (proj1 M) Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _ & Tx & Fm & Mf & End & _).
pose proof(dispatch_fee_names x t _ _ _ _ _ _ (proj1 M) Fee Enter Run)as G.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i [64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(run_memory_cell body call a (proj1 M)(separated_fee_writes x _ _ _ _ _ frame a (proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbo.checked_callee _ _ _ _ _ _ (proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns (proj1(proj1 Gr)) Own Ptr Top
(N.le_refl _) _ _ D B (fun a Fit _=>Low a Fit) LogTx _ Fee0 St);now rewrite Globals. }
split;[|exact(tx_rows_ready_low call t tx hp hp Rows0 Ptr Top (N.le_refl _) D B ltac:(lia) Low)].
split.
{ destruct After as(A0 & S0 & T0 & K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA & _)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0 & _ & _ & _ & H0 & _ & _ & B0 & B1 & B2 & B3 & B4 & _).
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top A (conj(N.le_refl _)Cap) ltac:(lia) ltac:(lia) ltac:(lia) _ _ D B _ Cold Cache).
+ now rewrite Globals.
+ intros;now rewrite Globals.
+ intros;now apply Low.
- refine(transfer_fields_message_write call t bs tx msg fence first addresses hp hp 48 frame owns (proj1(proj1 Gr)) Own
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) D B _ _ _ Fields).
+ now rewrite Globals.
+ intros;now apply Low.
+ apply Word;exact(message_outside_fee_words frame Fr).
Qed.
End QbTN.

Module QaBf.
Import QaI5 QaxV QIm QFF QxD QVw QMa Qoj Qbw Qhx QbC Qc7 Qac.
Import QdJ Qap.
Import QaKj QfO QaQ QaO Qai QgP QKh.
Import QEX Qpl.
Import QPD QiQ Q6T Q38 Qbg.
Import Qt8 QEy.
Import QLu QxX.
Import Qxf QMm Qfd QcT.
Import QaHf Qsk.
Import QaCd Qaw Qas Qaz.
Import QIg.
Import QNe QtW Qet QhK Qav Qdx QZ.
Import QdM.
Import QKE Qns QmU Qtt Qcm Qao Qah.
Import Qan.
Import Qu8 QkK QdI Qep Qk9 QJ Qbt Qca Qh7.
Import Qsd Qfa.
Import QJo Qnq.
Import Qwn.
Import QnX.
Import QaAT Qd5.

Import Qcn Qhu QLW Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qit QY QT Qca QaW QiQ QU Qps Qav Qbn Qbg QgZ QaK Qak Qep QQ QaR Qd2 Qet Qrq Qab Qai Qbz Qh7 Qvg QgK QyN QJR QfA QJ QaY Qac Qag QLc QuS Qq7 QCw Qdw Qhg QBS QkK QdI QgP Qdx QeO Qaa QaQ QGl QN QG Qdd Qad Qbk Qbs Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QF0 QFO QpM Qli.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QNs QPm Qa4 Qex QM9 Qam Qaq.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition cache_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last /\forall a,authorization_header_address frame msg tab a ->memory last a=memory head a.

Theorem dispatch_from_cache_loop (after:S) frame:
mapped start ->reached QG.entry_call start process_child_tail after ->
frame_record frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->message_warm_handle after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
cache_authorization_loop after frame ->
initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient (tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack Pl Bo Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active Live.
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) To)as Md.
pose proof(eq_trans(delegation_entry_memory depth x site args (proj1 Md)Visit Here) Eq)as Copy.
assert(Same:memory_globals call=memory_globals after)by exact Copy.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof(entry_reached depth_prepare depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ Md Visit)) Fn Look)as Shape;subst body.
assert(Rd:eval call authorization_msg=Some(ValWord msg)).
{ apply(frame_slot_read call frame 112 msg Active (scalar_frame_access call frame 112 Mc Rec ltac:(lia) eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:ordinary_recipient_cells call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold gas_cell in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=preparation_outcome raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[finish_or_error]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(authorization_loop_cut call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet)msg fence first owns
Mc (proj1 Live) Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Nonempty:~exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)).
{ unfold gas_cell in Non;rewrite(f_equal fst Eq:memory depth=memory after)in Non;exact Non. }
destruct(Loop call tab written second upper head last te ben auths count r Global Same (ex_intro _ depth(conj To(conj Eq Inside))) Active Target Slot Nonempty H Base Order St New DataHead Fg Site Run Good ltac:(lia) Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(Final & Words).
split.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns last y Rec Region
(mapped_preserved _ head _ _ Run (path_mapped _ _ _ _ Mc Site)) (f_equal (@globals _ _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End) _ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal (@memory _ _) End:memory y=memory last)).
- intros other _ Ot _ _ a Hit.
pose proof(proj1 Ot)as T;rewrite Handle in T;injection T as <-.
destruct Fg as(_ & _ & _ & _ & Before).
destruct(proj1(proj1(proj1 Live)))as(hp & os & fs & wm & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds _ _ Pack)as Bound.
rewrite(f_equal (@memory _ _) End:memory y=memory last),(Words a Hit).
apply Before;exact(authorization_words_outside frame msg tab written pl bo a Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (or_intror Hit)).
Qed.
End Tail.
End QaBf.

Module QbJH.
Import QbY.
Import Qbn QU Qan.
Import QblZ QaDc Q52 Qabz QRp QcT QaQ.
Import Qar.
Import Qak QQ Qbt Qbg.
Import Qae QdM Qaq.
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
Import Qav Qah QQ QG Qaf QJ Qan Qaa Qab Qad Qa4 Qak2 QaP Qap Qbo Q6z QRp Qoj QbC Qd2 Qc8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QcW QhR Qr6 QkW Qax QjX QanW Qu8 Qazm QpM Qwn Q0s Qc9 Qcx QhU QIm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaE9 Q18 QabB QZD QZi QKw QaQ QdI QCc Quf QEt Qzu QZ QgP Qfe QPD Qam QY QIe Qhz Qbj QaX Qli QI5 Qbd.

Import QQc QbTJ QIl QadN QaA Qyi QjZ QboF Qaw Qas Qsk Qcs Qfd.

Import Qbw6 QaqW Qa7 QaV Qgf Qasy.
Local Definition check_site(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "validate_authorization_checks")
|panLang.Call _ f _=>bool_decide(f=strlit "validate_authorization_checks")
|_=>false end.
Local Example check_parent:collect_sites(immediate_mark check_site)capture_authority=[Seq recovery_warm check_after_warm].
Proof. vm_compute;reflexivity. Qed.

Theorem validate_from_capture {F}(sc u:state 64 F) q args:
lreach capture_authority sc q u ->calls_here q(strlit "validate_authorization_checks")args ->
args=[auth_arg;Var Local(strlit "rec")] /\
exists p ls rt rv z b loc sh v t,
QJ.entry_call sc(strlit "recover_authority")[auth_arg]p ls rt /\
evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) /\rv<>ValWord(n2w 0) /\
let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
lreach capture_authority sc recovery_warm w /\
QJ.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh /\
evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) /\u=set_locals(locals w)t.
Proof.
intros Path Here.
assert(Mark:check_site q=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(ProofBatch0087.QaqW.singleton_parent check_site capture_authority sc q u _ eq_refl check_parent Path Mark)as(w & Prefix & Edge).
inversion Edge;subst;clear Edge;[discriminate Mark|].
destruct Here as[_ <-];split;[reflexivity|].
assert(At:lreach capture_authority sc recovery_warm w)by(eapply lrs;[exact Prefix|apply l_seql]).
destruct(capture_warm_origin sc w recovery_warm [Var Local(strlit "rec")] At (conj eq_refl eq_refl))
as(ls & p & rt & rv & z & E & Run & W & _ & Nz).
match goal with H:evaluate(recovery_warm,_)=(None,_)|-_=>
destruct(call_none _ _ _ _ H)as(b & loc & sh & v & t & En & Eval & EndRun)end.
subst w.
exists p,ls,rt,rv,z,b,loc,sh,v,t;exact(conj E(conj Run(conj Nz(conj At(conj En(conj Eval EndRun)))))).
Qed.
End QbJH.

Module QbOc.
Import panProps.
Import Qbl Qce.
Import QFF QIl Qa7 Qbg QuT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QRM Qdw QaQ QMN Qaje QIA QcT Qaw Qbn Qas Qab QQ Qfd Qcs Qqm Qa2 QaJ Qa3 QaS QJ Qaf Qaa Qan QZ QU QN QT Qad Qam QaD Qag QeM Qao Qqr QdM.
Import QaeV Qsk Qg9 QbY Qax QqD.
Import Q8n QazG Q4K.
Import QeR.
Import Qjv.
Open Scope N_scope.

Import Qaxs Qaks Qid QjZ Qc8 Qas4 Qas0 Qfa.
Local Opaque evaluate guest_table guestAst.

Import QbE5 QjZ Qdy QIm QaKN Qhq Qbt.
Local Example loop_authority_arguments:
allcalls(strlit "account_exists")authorizations_loop=[[Var Local(strlit "authority")]] /\
allcalls(strlit "get_pre_state_account")authorizations_loop=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.

Lemma body_query_argument {F}(head u:state 64 F)q f xs b ls rt key:
(f=strlit "account_exists" \/f=strlit "get_pre_state_account") ->
mapped u ->lreach authorizations_loop head q u ->calls_here q f xs ->
QJ.entry_call u f xs b ls rt ->has_word u(strlit "authority")key ->
has_word(set_locals ls(dec_clock u))(loop_key_name f)key.
Proof.
intros Which Mu Path Here Enter Auth.
pose proof(allcalls_reach f _ _ _ _ xs Path Here)as InA.
destruct loop_authority_arguments as(A1 & A2);destruct getter_lookups as(L1 & L2).
unfold has_word in Auth.
destruct Which as[->| ->].
+ rewrite A1 in InA;destruct InA as[<-|[]].
destruct(checked_scalar_call_argument u(strlit "account_exists")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L1 eq_refl eq_refl)as(w & _ & V & K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as <-;exact K.
+ rewrite A2 in InA;destruct InA as[<-|[]].
destruct(checked_scalar_call_argument u(strlit "get_pre_state_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L2 eq_refl eq_refl)as(w & _ & V & K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as <-;exact K.
Qed.

Import QbIZ Qbw6 QbXe QQc QbJH Q52 Qag Qas0 QbC Qa4 Q84 QaY QuT QaB QjZ.
Theorem capture_leaf_calls {F}(head s t:state 64 F) o lower(P:state 64 F->Prop):
mapped s ->lreach authorizations_loop head capture_authority s ->
evaluate(capture_authority,s)=(o,t) ->launch_flow o ->lower<=clock t ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q f xs u b ls rt o t,(f=strlit "recover_authority" \/f=strlit "validate_authorization_checks") ->lreach authorizations_loop head q u ->lreach capture_authority s q u ->
calls_here q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->P call ->P t) ->
(forall ls1 body1 rt1 rv z b ls rt o' t',
QJ.entry_call s(strlit "recover_authority")[auth_arg]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals s)z) in
(exists q,lreach capture_authority s q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->finish_or_error o' ->P s ->P(set_locals ls(dec_clock u)) ->P t') ->
P s ->P t.
Proof.
intros M Lc Run Flow Time Same Writer WarmStep Ps.
refine(mapped_lexical_check capture_authority s P pure_statement selector_writer M Same _ _ capture_selector_quote o t Ps Run Flow).
- intros q Pure x o0 z Path Live E Good;pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z Mx(arithmetic_read_only_sound no_reads no_reads_sound q Pure x z o0(proj1 Mx)E)D B Live).
- intros q f xs Write Here x body ls rt o0 z Path Live En E Good.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
assert(Pc:P(set_locals ls(dec_clock x)))by exact(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Live).
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Path)Here En)as Whole.
pose proof(reached_return_time _ _ _ _ Whole)as Later;rewrite Run,E in Later;cbn[snd]in Later.
pose proof(join_lexical_paths _ _ _ _ _ _ Lc Path)as Lq.
destruct(selector_writer_cases f Write)as[-> |[-> | ->]].
+ exact(Writer q(strlit "recover_authority") xs x body ls rt o0 z (or_introl eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
+ destruct(capture_warm_origin s x q xs Path Here)as(ls1 & body1 & rt1 & rv & z1 & Enr & Er & -> & -> & Nz).
exact(WarmStep ls1 body1 rt1 rv z1 body ls rt o0 z Enr Er Nz(ex_intro _ q Path)En E Good Ps Pc).
+ exact(Writer q(strlit "validate_authorization_checks") xs x body ls rt o0 z (or_intror eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
Qed.

Theorem validation_entry {F}(sc u:state 64 F) q args fn ll shape (owns:word 64->N->Prop) (P:word 64->state 64 F->Prop):
mapped u ->lreach capture_authority sc q u ->calls_here q(strlit "validate_authorization_checks")args ->
QJ.entry_call u(strlit "validate_authorization_checks")args fn ll shape ->
(forall key x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P key x ->P key y) ->
(forall p ls rt rv z b loc sh v t,
QJ.entry_call sc(strlit "recover_authority")[auth_arg]p ls rt ->
evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
lreach capture_authority sc recovery_warm w ->
QJ.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh ->
evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) ->
exists key,rv=ValWord key /\P key t /\
owned_query 20(with_authority owns key)key) ->
let entry:=set_locals ll(dec_clock u) in
exists key,has_word u(strlit "rec")key /\has_word entry (strlit "authority")key /\
P key entry /\owned_query 20(with_authority owns key)key.
Proof.
intros Mu Path Here Enter Same Warm entry.
destruct(validate_from_capture sc u q args Path Here)as(-> & p & ls & rt & rv & z & b & loc & sh & v & t & Enr & Er & Nz & At & En & Run & EndRun).
destruct(Warm p ls rt rv z b loc sh v t Enr Er Nz At En Run)as(key & Erv & Pt & Q).
assert(Fv:FLOOKUP guest_table(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(function_body guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument u _ _ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mu)Enter Fv eq_refl eq_refl)as(arg & _ & A & K).
assert(Rec:has_word u(strlit "rec")key).
{ unfold has_word;rewrite EndRun;cbn[set_locals set_var locals];now rewrite FLOOKUP_UPDATE,Erv. }
cbn[eval lookup_kvar]in A;unfold has_word in Rec;rewrite Rec in A;injection A as <-.
subst u;exists key;exact(conj Rec(conj K(conj(Same key t entry Mu eq_refl eq_refl eq_refl Pt)Q))).
Qed.
End QbOc.

Module QdA8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QU Qlr Q2A Qc8 Qcj QdS Qa7 Qdy QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.

Import QFF QaL QtU QaqB Qao Qan QuT.

Import Q84 QaB QaZ Qhx QN5 Qmd Qod QT QQ Qab QN QZ Qac Qabz QRp QbI Qam.
Import SourceSemantics Parameters.

Import QQc Qag Qbt QaY QjZ QY Qan.
Open Scope N_scope.

 
Theorem selected_validation {F}(s t:state 64 F)key0:
mapped s ->has_word s(strlit "authority")(n2w 0) ->evaluate(selection_test,s)=(None,t) ->
has_word t(strlit "authority")key0 ->key0<>n2w 0 ->
lreach selection_test s capture_authority s /\
exists check fn ll shape ok y,
lreach capture_authority s check_after_warm check /\
QJ.entry_call check(strlit "validate_authorization_checks")[auth_arg;Var Local(strlit "rec")]fn ll shape /\
has_word check(strlit "rec")key0 /\
evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) /\
memory_globals t=memory_globals y /\memaddrs t=memaddrs y /\be t=be y /\clock t<=clock y.
Proof.
intros Ms Zero Run Chosen Nz.
destruct selection_ast as(A & B & C & Dd & E & G).
assert(Diff:s<>t)by(intros <-;unfold has_word in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
pose proof Run as Run0.
rewrite A in Run;destruct(changed_guard _ _ _ _ Run Diff)as(Edge1 & Next).
rewrite B in Next;destruct(changed_guard _ _ _ _ Next Diff)as(Edge2 & Capture).
assert(Path:lreach selection_test s capture_authority s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(normal_bind_clock _ _ _ _ _ s t Capture)as Tick.
pose proof Capture as Capture0.
destruct(normal_bind _ _ _ _ _ _ _ Capture)as(vs & body & ls & rt & val & z & endst & Args & Look & Recover & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "recover_authority")=Some([(strlit "auth",One)],(recovery_body,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as E1 _ E3;subst body rt|discriminate].
assert(Enr:QJ.entry_call s(strlit "recover_authority")[auth_arg]recovery_body ls One)by(exists vs;auto).
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in *.
pose proof Tail as Tail0.
unfold has_word in Chosen;rewrite leave_local_other in Chosen by discriminate.
assert(MidZero:has_word mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros <-;unfold has_word in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite Dd in Tail;destruct(changed_guard _ _ _ _ Tail Diff2)as(Edge3 & Sequence).
destruct(sequence_normal_parts _ _ _ _ Sequence)as(check & Warm & Checked).
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(keeps_local_sound kk (recovery_warm,mid) eq_refl _ _ Warm (or_introl eq_refl)). }
pose proof Checked as Checked0.
rewrite E in Checked;pose proof(normal_bind_clock _ _ _ _ _ check _ Checked)as Tick2.
destruct(normal_bind _ _ _ _ _ _ _ Checked)as(vv & fn & ll & shape & ok & y & fin & Args2 & Look2 & RunV & Accept & ->).
rewrite leave_local_other in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in *.
assert(ZeroLast:has_word last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros <-;unfold has_word in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(changed_guard _ _ _ _ Accept Diff3)as(_ & Assign).
pose proof Assign as Assign0.
destruct(local_assignment _ _ _ _ Assign)as(w & Read & Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as <-;injection Chosen as ->.
split;[exact Path|].
exists check,fn,ll,shape,ok,y.
assert(At:lreach capture_authority s recovered_test mid).
{ eapply lrs;[apply lr0|rewrite C;exact(l_cont _ _ _ _ _ s _ _ _ _ _ Enr Recover eq_refl eq_refl)]. }
split.
- rewrite Dd in At;eapply lrs;[eapply lrs;[exact At|exact Edge3]|apply l_seqr;exact Warm].
- split;[exists vv;auto|].
split;[unfold has_word;rewrite Keep;exact Rec|].
split;[exact RunV|].
pose proof(path_mapped _ _ _ _ Ms(lreach_reached _ _ _ _ At))as Mm.
pose proof(mapped_preserved _ _ _ _ Warm Mm)as Mc.
assert(My:mapped y)by exact(mapped_preserved _ _ _ _ RunV Mc).
assert(Ml:mapped last)by exact My.
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Assign Local(strlit "authority")(Var Local(strlit "rec")))eq_refl last fin _(proj1 Ml)Assign0)as Df.
destruct(evaluate_invariants _ _ _ _ Assign0)as(Dfm & _ & Bfm & _).
pose proof(evaluate_clock _ _ _ _ Assign0)as Time.
exact(conj Df(conj Dfm(conj Bfm Time))).
Qed.
End QdA8.

Module QbOd.
Import QdA8 Q52.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QU Qlr Q2A Qc8 Qcj QdS Qa7 Qdy QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.

Import QFF QaL QtU QaqB Qao Qan QuT.

Import Q84 QaB QaZ Qhx QN5 Qmd Qod QT QQ Qab QN QZ Qac Qabz QRp QbI Qam.
Import SourceSemantics Parameters.

Import QQc Qag Qbt QaY QjZ QY Qan.
Open Scope N_scope.


Import QaX2 QaZo Qa4y QbC QyG QaQ Qhq QcT.
Lemma guard_or_same {F} g body(s t:state 64 F)o:
evaluate(If g body Skip,s)=(o,t) ->
s=t \/lchild(If g body Skip)s body s /\evaluate(body,s)=(o,t).
Proof.
intros Run;destruct(if_cases _ _ _ _ _ _ Run)as[(w & V & E)|(_ & ->)];[|now left].
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- right;exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as _ Eq;exact(or_introl Eq).
Qed.

 
Theorem run_reserved_selection {F}(head last:state 64 F)r(P:state 64 F->Prop)lower
(owns:word 64->N->Prop)(Ext:word 64->state 64 F->Prop):
mapped head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall s o t,lreach authorizations_loop head capture_authority s ->
evaluate(capture_authority,s)=(o,t) ->launch_flow o ->lower<=clock t ->P s ->P t) ->
(forall s check fn ll shape ok y key,
lreach authorizations_loop head capture_authority s ->P s ->
lreach capture_authority s check_after_warm check ->
QJ.entry_call check(strlit "validate_authorization_checks")[auth_arg;Var Local(strlit "rec")]fn ll shape ->
has_word check(strlit "rec")key ->key<>n2w 0 ->
evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) ->lower<=clock y ->
Ext key y /\owned_query 20(with_authority owns key)key) ->
(forall key s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->mapped s ->Ext key s ->Ext key t) ->
(forall m key o y,lreach authorizations_loop head valid_authority_body m ->
has_word m(strlit "authority")key ->key<>n2w 0 ->
Ext key m ->owned_query 20(with_authority owns key)key ->
evaluate(valid_authority_body,m)=(o,y) ->launch_flow o ->lower<=clock y ->P m ->P y) ->
P head ->P last.
Proof.
intros Mh Run Flow Cut Same Capture Post Carry Body Init.
refine(run_authorization_site head last r P lower Mh Run Flow Cut Same _ Init).
intros s o t Lex Site Out Time Ps.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lex))as Ms.
destruct selection_shapes as(_ & _ & _ & _ & Shape & _).
pose proof Lex as L;rewrite Shape in L.
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Test.
assert(Keep:forall m z,evaluate(selection_test,s)=(z,m) ->launch_flow z ->lower<=clock m ->P m).
{ intros m z E Fin T;destruct selection_ast as(A & B & _).
rewrite A in E,Test;destruct(guard_or_same _ _ _ _ _ E)as[<-|(Edge & E1)];[exact Ps|].
pose proof(lrs _ _ _ _ _ _ Test Edge)as Next.
rewrite B in E1,Next;destruct(guard_or_same _ _ _ _ _ E1)as[<-|(Edge2 & E2)];[exact Ps|].
exact(Capture s z m (lrs _ _ _ _ _ _ Next Edge2)E2 Fin T Ps). }
refine(selection_site_step s t o P lower Ms Same _ _ _ Site Out Time Ps).
- intros z m E Fin T _;exact(Keep m _ E Fin T).
- intros m E T _;exact(Keep m None E Logic.I T).
- intros m key z y Sel K Nz Pm Ev Fin Lo.
pose proof(evaluate_clock _ _ _ _ Ev)as Cm;change(clock y<=clock m)in Cm.
pose proof(selection_site_zero head s(proj1 Mh)Lex)as Zero.
destruct(selected_validation s m key Ms Zero Sel K Nz)
as(At & check & fn & ll & shape & ok & v & Path & En & Rec & Eval & Eq & Dom & Byte & TimeV).
destruct(Post s check fn ll shape ok v key(join_lexical_paths _ _ _ _ _ _ Test At)Ps Path En Rec Nz Eval ltac:(lia))as(Hv & Q).
pose proof(path_mapped _ _ _ _ Ms(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ At Path)))as Mc.
pose proof(Carry key v m Eq Dom Byte(mapped_preserved _ _ _ _ Eval Mc)Hv)as Hm.
assert(Guard:eval m valid_authority_guard=Some(ValWord(n2w 1))).
{ rewrite(authority_guard_value m key K);destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Sel))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
exact(Body m key z y (lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard))K Nz Hm Q Ev Fin Lo Pm).
Qed.
End QbOd.

Module QbTO.
Import Qas4 QMb Qaen QiL.
Import QapC QSc Qabk QIe.
Import Qbjv.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QRS Qbt QeR Qag Qab QQ QG Qaf QJ Qan Qaa.
Open Scope N_scope.

Import QHC Qjv Qbl Qce QN QT QaY QbC Qa4 QdM Qbg Qao.
Local Opaque evaluate guest_table guestAst.


Import Qoj QFF.

Import SourceSemantics Parameters.
Import Quf QYH Qafh QaeH QdI QkK Qep Qhx QxD Qbw QZ Qad Qae Qbg.

Import QuT Qa7 QEt QVX.

Import Q85 Qu8 Q54 Qam2 Qaq Qca.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qam3 Q84 Qay6 Qas0 QQc Qdy Qhq.
Local Example accepted_calls:
allcalls(strlit "recover_authority")valid_authority_body=[] /\
allcalls(strlit "validate_authorization_checks")valid_authority_body=[].
Proof. vm_compute;split;reflexivity. Qed.

Section Accepted.
Context (start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a.

Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem accepted_body_run (m last:S) r:
mapped start ->reached QG.entry_call start authorizations_loop head ->
lreach authorizations_loop head valid_authority_body m ->
evaluate(valid_authority_body,m)=(r,last) ->launch_flow r ->lower<=clock last ->
(forall q f xs u b ls rt o t,writer_nowarm f=true ->
f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->
lreach valid_authority_body m q u ->
calls_here q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->live call ->live t /\(Track call ->Track t)) ->
live m ->live last /\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x /\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B ((Ls & Rs) & J0);split.
2:{ intros First;destruct(J0 First)as(A & C & L & Fee & St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t (proj1(proj1(proj1(proj2 Ls)))) owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(loop_rows_same s t tx Rs (f_equal fst Eq)(f_equal snd Eq) D B)). }
assert(Step:forall q f xs u b ls rt o t,writer_nowarm f=true ->
lreach valid_authority_body m q u ->
calls_here q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut (Old & J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post & J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,alloc_code_mark q=true ->lreach valid_authority_body m q s ->evaluate(q,s)=(o,t) ->
launch_flow o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut ((((Layout & Tables & Pair & Words) & _ & (Cold & Cache) & Fields) & Rows0) & J0);pose proof(lreach_reached _ _ _ _ Lex)as Visit.
pose proof(publisher_identified start s q (proj1 M)(reached_trans _ _ _ _ _ _ Global (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(registered_publisher_prefix s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)
as(hp & mid & fin & H & Site & Dst & Pub & End & Live & Top & Size & Cells & Names).
pose proof(lreach_reached _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(authorization_tables_floor s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout (proj2 Tables) Ms H Top (aligned_heap_next _ _) ltac:(lia) _ D (reached_byte_order _ _ _ _ PubReached) _).
+ intros k [<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+ intros c Fit;apply Cells;now left.
- apply(authorization_tables_frame s mid written second hp _ Pair H Top (aligned_heap_next _ _) ltac:(lia) D (reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite <- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns
(proj1(proj1 Tables)) owned H Top ltac:(lia) (Names (strlit "bs") ltac:(discriminate)) (Names (strlit "ts") ltac:(discriminate))
D (reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a (or_introl Bound)) L0
(Names journal_key ltac:(discriminate)) Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Lim & _).
pose proof(warm_heap_unique s h0 hp H0 H)as Eq0;subst h0.
refine(tx_rows_ready_low s mid tx hp _ Rows0 H Top ltac:(lia) D (reached_byte_order _ _ _ _ PubReached) ltac:(lia) _).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48
H Top (aligned_heap_next _ _) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (Names (strlit "ws") ltac:(discriminate)) _
D (reached_byte_order _ _ _ _ PubReached) _ Cold Cache).
+ intros k [->| ->];apply Names;discriminate.
+ intros a Low _;apply Cells;now left.
- refine(transfer_fields_message_write s mid bs tx msg fence first addresses hp _ 48 ev owns (proj1(proj1 Tables)) owned
H Top ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D (reached_byte_order _ _ _ _ PubReached)
(Names (strlit "ts") ltac:(discriminate)) _ _ Fields).
+ intros a Low _;apply Cells;now left.
+ unfold gas_cell;apply Cells;right.
destruct rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz & Cap);change(w2n(heap_next hp(n2w 24))<=scratchStart)in Cap.
rewrite frame_slot_offset by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach valid_authority_body m publish_code mid)by(exact(join_lexical_paths _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(mapped_lexical_check publish_code mid Joint (fun _=>false) outside_capture Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(join_lexical_paths _ _ _ _ _ _ At V)as Caller.
pose proof(lreach_reached _ _ _ _ Caller)as VC.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(reached_return_time _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(outside_capture_cases f Write)as(W & Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia)
(Same x (set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC) eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t (mapped_preserved _ _ _ _ Pub Mm) (f_equal (@memory_globals _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End)Fin). }
exact(run_valid_body_writers m last r Joint lower Mbody E Flow Time Same Buffer Step (conj Init(fun J=>J))).
Qed.
End Accepted.
End QbTO.

Module QaZC.
Import QaE.
Import QaGF QblY Qaen Qaeb.
Import Qfy.
Import QbTC QatD.
Import QaQ7 QapC QbTD QSc.
Import QbTF Qd5.
Import QeM.
Import QbTH QaH7 Qaxs.
Import QasE Qnq.
Import QblX QbTI Qav.
Import QbOb QaTV.
Import Qam3 QbE5 Qc8 Qhq.
Import Qas0 QQc QbTK.
Import Qbrl Qah Qbb.
Import QdA7 Qsk.
Import Qas4 QbTL Qbv Qxf Qaw Qas.
Import QjX.
Import QblZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa4 QZZ Qrq Qk9 Qtt QmU QHg Qan QdM Qcm QbK QCw QI2 Qps Qca Qbz Qav Qqk QkK QdI Qep Qvg QaH QgZ Qdw Qhg QaQ QBS Q9r QgP Qaw Qbn Qas QfO Qfe Qam Qet Qdd QiQ Qbk Qad QY QZ Qae QQn QAE QgK Qh7 Qaj1 QfA QaK Qcn QaL Qd2 Qaa Qac Qag QaY QJ Qaf QG QQ QN QT Qab QaR QeO QU Qak Qai Qbg Qbs Qdx ProtectedGlobal Qah QaW.
Import Qt8 Q7d Qalo QAf.
Import QxX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qaka Qak0 Q2q Qh4 Qb7 QKg QaK Qap3 QalH Qzu Quc QCe QCf.
Import QapO Qabd Qapu Qapv QanE QaeT QHA QagJ Qak1 QakB QaeV Qbn.
Import Qaq.

Import Q85 Quf QYH.
Import QvJ.
Import QaeI Qack Q9q Qar Qam QRp Qabe Qa7 QEt Qaem QCc Qye.
Import QbTN QanW QaBf.
Import QaI5 QaxV QIm QFF QxD QVw QMa Qoj Qbw Qhx QbC Qc7 Qac.
Import QdJ Qap.
Import QaKj QfO QaQ QaO Qai QgP QKh.
Import QEX Qpl.
Import QPD QiQ Q6T Q38 Qbg.
Import Qt8 QEy.
Import QLu QxX.
Import Qxf QMm Qfd QcT.
Import QaHf Qsk.
Import QaCd Qaw Qas Qaz.
Import QIg.
Import QNe QtW Qet QhK Qav Qdx QZ.
Import QdM.
Import QKE Qns QmU Qtt Qcm Qao Qah.
Import Qan.
Import Qu8 QkK QdI Qep Qk9 QJ Qbt Qca Qh7.
Import Qsd Qfa.
Import QJo Qnq.
Import Qwn.
Import QnX.
Import QaAT Qd5.

Import Qcn Qhu QLW Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qit QY QT Qca QaW QiQ QU Qps Qav Qbn Qbg QgZ QaK Qak Qep QQ QaR Qd2 Qet Qrq Qab Qai Qbz Qh7 Qvg QgK QyN QJR QfA QJ QaY Qac Qag QLc QuS Qq7 QCw Qdw Qhg QBS QkK QdI QgP Qdx QeO Qaa QaQ QGl QN QG Qdd Qad Qbk Qbs Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QF0 QFO QpM Qli.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QNs QPm Qa4 Qex QM9 Qam Qaq.
Import QbJH QIl Q52 QcT QjZ Qbw6 Qasy QdI.
Import QbOc QbOd QbTO Q84 QaKN Qdy Qa7 Quf QFF QuT.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition joint_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last /\(loop_rollback bs tx log fence head ->loop_rollback bs tx log fence last) /\forall a,authorization_header_address frame msg tab a ->memory last a=memory head a.

Theorem dispatch_loop_from_writers input ctxt s0 k (after:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->
owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->
w2n(block_key_address bs)+52<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
mapped start ->reached QG.entry_call start process_child_tail after ->
opened_child_layout after frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\
index_message_separation after msg) ->
process_cache_exit start after bs arr tx msg fence first packet ->
creation_journal_bounds bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p x,reached process_child_tail after p x ->creation_journal_names x log) ->
tx_rows_ready after tx ->
joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same (depth & ToDepth & EqDepth & ToCall) Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite (proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite (Qbg.reached_byte_order _ _ _ _ Global),(Qbg.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(registered_scan_same_data after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter
(f_equal fst Same)(f_equal snd Same) Dom Byte Own Scan)as(CallScan & CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr & Low & High & _);unfold sourceBase in Low;lia).
destruct(authorization_catalog_at_loop_head call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns
Mcall CallScan CallIndex BsFloor H Fg (proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory & _ & Lookup & IndexCover).
pose proof(authorization_layout_initial written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base
(authorization_tables_initial head written second upper Base Order St New)(proj1 New) Directory Lookup IndexCover)as InitialLayout.

pose proof(proj1(proj1 Scan))as(hp & os & fs & ws0 & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as <-.
destruct FreeHead as(w & (Field & Head) & BeforeTab & MsgB & TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as <-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n heap_limit<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA & _)];[|left;lia].
exact(authorization_words_outside frame msg tab hp pl bo a Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet process_child_tail after D Origin (reached_root _ _))as(bs0 & Bs0 & Key0).
rewrite Bs in Bs0;injection Bs0 as <-;exact Key0. }
assert(Link:gas_cell head msg 152=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept by(left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:gas_cell head tab 72=Word(n2w 0)).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept by(left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:gas_cell head frame 168=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo & Hi & _);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x /\tx_rows_ready x tx).
set(Extra:=fun (key p:word 64)(len:N)=>p=key /\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) x /\tx_rows_ready x tx).
set(P:=fun x=>P0 x /\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x /\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm ((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first (with_authority owns key) L0 x y
(proj1(proj1(proj1(proj2 Old)))) (or_introl Own) Eq Dm Bm Fee Store0). }
split;[|exact(loop_rows_same x y tx Ry (f_equal fst Eq)(f_equal snd Eq) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) (or_introl Own) Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',
lreach authorizations_loop head capture_authority sc ->
QJ.entry_call sc(strlit "recover_authority")[auth_arg]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals sc)z) in
(exists q,lreach capture_authority sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->finish_or_error o' ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in
P sc ->exists key,rv=ValWord key /\
Ext key t' /\owned_query 20(with_authority owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u (q & Path) En Run Fin live (Old & J0).
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ Lex))as Rc.
pose proof(reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Path))as Ru.
assert(Cur:active_child u frame).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite <-E in WarmStep.
destruct(WarmStep (reached_trans _ _ _ _ _ _ Global Rc) Enr Er Nz Rec Prefix ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)
Sub Order Link Free TabHead Cur En Run Fin Old)as(k0 & V0 & Live0 & RowsK & Query0 & J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }

pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm ((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y
(proj1(proj1(proj1(proj2 Old)))) Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(loop_rows_same x y tx Ry (f_equal fst Eq)(f_equal snd Eq) Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(loop_head_tx_rows after call head tx hp Rows0 Same Dom Byte ltac:(unfold heap_ptr_at;rewrite(f_equal snd Same:globals call=globals after);exact Ptr) ltac:(lia) Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj (proj1 DataHead)(conj(authorization_tables_initial head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y ((Result & Ry) & J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:runtime_tables_owning y bs tx msg fence first owns).
{ exact(runtime_table_restriction y bs tx msg fence first (with_authority owns key) owns (fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns (Extra key) y
(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) y owns Result Small)). }
assert(Sites:forall selected b entry (R:word 64->N->Prop),
(forall b0 len,owns b0 len ->R b0 len) ->
reached deleg_body call b entry ->mapped entry ->
(forall field x,reached b entry(dispatch_set_call field)x ->field<>transaction_code ->
exists key,has_word x(strlit "addr")key /\owned_query 20 R key) ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra selected) b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)
by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns (Extra selected)
lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia) ltac:(lia) PlBs BoTx KeyBo BeforeTab ltac:(lia) _).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_ & <-).
pose proof(reached_trans _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (proj1 Mcall)
(eq_refl:keeps_key sk_key after_init_name deleg_body=true) Inside));exact Key. }
assert(Child:active_child x frame).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning sub bs tx msg fence first Kx /\owned_query 20 Kx key
end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab (Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M (reached_trans _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab (Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M (reached_trans _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];
match type of Visit0 with
| reached _ _ (dispatch_set_call ?field) _ =>
destruct(Keys field x Visit0 ltac:(discriminate))as(key & Name & Query);
exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))
end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns (Extra selected) D)as StepW.
rewrite <-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth
(reached_trans _ _ _ _ _ _ ToCall(reached_trans _ _ _ _ _ _ At SiteW)) RunW FlowW TimeW (Inc _ _ Prefix)
ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia) Prior)as(PostW & NextW).
split;[exact PostW|].
intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT (NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }

assert(ReadStep:forall q f xs u b ls rt o y selected,
let R:=with_authority owns selected in writer_nowarm f=true ->List.In f loop_readers ->
lreach authorizations_loop head q u ->calls_here q f xs ->QJ.entry_call u f xs b ls rt ->
let entry:=set_locals ls(dec_clock u) in
evaluate(b,entry)=(o,y) ->finish_or_error o ->lower<=clock y ->
(f=strlit "get_code" \/exists key,has_word entry(loop_key_name f)key /\owned_query 20 R key) ->
E0 selected entry ->E0 selected y /\(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(dispatch_set_call field)x ->field<>transaction_code ->
exists key,has_word x(strlit "addr")key /\owned_query 20 R key).
{ intros field x Vis Ne.
rewrite(Qc8.entry_body _ _ _ _ _ _ (proj1 Mu) Enter)in Vis.
destruct(authorization_mark_key entry x f field Write Read (proj1 Mu) Vis Ne)as(Nc & Keep).
destruct Addr as[Bad|(key & Nm & Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra selected)
input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time
(reached_trans _ _ _ _ _ _ Global At) Rec (Inc _ _ Own) Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }

assert(Validate:forall sc q u xs b ls rt o y,
lreach authorizations_loop head capture_authority sc ->P sc ->
lreach capture_authority sc q u ->calls_here q(strlit "validate_authorization_checks")xs ->
QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,y) ->finish_or_error o ->lower<=clock y ->
exists key,has_word u(strlit "rec")key /\Ext key y /\owned_query 20(with_authority owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(join_lexical_paths _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lq))as Mu.
destruct(validation_entry sc u q xs b ls rt owns Ext Mu Path Here Enter Carry
(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>
Captured sc ls0 p rt0 rv z b0 loc sh (Some(panSem.Return v)) t Lex Enr Er Nz
(ex_intro _ recovery_warm Path0) En Run Logic.I Old))
as(key & Name & Arg & Live & Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q (strlit "validate_authorization_checks") xs u b ls rt o y key
ltac:(vm_compute;reflexivity) ltac:(right;left;reflexivity)
Lq Here Enter Eval Fin Time (or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok & J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_ & _ & _ & Words) & DataLast) & _) & J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(run_reserved_selection head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(capture_leaf_calls head sc y o lower P (path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lex)) Lex Run Fin Time SameP _ _ Old).
+ intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
* pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite <-E in StepR.
split.
1:exact(StepR (reached_trans _ _ _ _ _ _ Global Local) Here Enter Eval Flow Rec Prefix
ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite <-E in Ret.
exact(Ret (reached_trans _ _ _ _ _ _ Global Local) Here Enter Eval Flow Prefix
ltac:(apply Sub;left;left;apply active_key_region) Dig Sp PlBs
(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
* destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key & _ & Result & _).
exact(Drop key z Result).
+ intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key & _ & Res & _);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc check_after_warm check [auth_arg;Var Local(strlit "rec")] fn ll shape (Some(panSem.Return ok)) y
Lex Old Path (conj eq_refl eq_refl) En Eval Logic.I Time)as(key' & Name' & Result & Q).
unfold has_word in Name,Name';rewrite Name in Name';injection Name' as <-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=with_authority owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y /\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns (Extra key)
(Inc _ _ Own) Order Rec Outside m y o M (reached_trans _ _ _ _ _ _ Global Site) Lex Eval Flow Cut _ (proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(join_lexical_paths _ _ _ _ _ _ Lex Path)as Lq.
pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Local))as G.
assert(CurEv:active_child u frame)by(unfold active_child;rewrite G;exact Active).
destruct(fee_entry f)eqn:Fee.
+ destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns (Extra key)
Mu CurEv Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (Inc _ _ Own) Fee Enter Run Prior)as(PostF & KeepF).
split;[exact PostF|].
intros(A0 & B0 & L0 & F0 & S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+ destruct(classic(f=strlit "get_code"))as[->|Ncode].
* exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity) Lq Here Enter Run Fin Time (or_introl eq_refl) Prior).
* destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:has_word u(strlit "authority")key).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(body_query_argument head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time (or_intror(ex_intro _ key(conj Arg Q))) Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(writer_nowarm_cases f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];
try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall (R0:word 64->N->Prop) p x y0 v,
(forall a len,R a len ->R0 a len) ->
(p=function_body guestFn_get_account \/p=function_body guestFn_modify_state_commit) ->
reached deleg_body call p x ->has_word x(strlit "addr")key ->owned_query 20 R0 key ->
evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns (Extra key) in
live x ->tx_rows_ready x tx ->(live y0 /\tx_rows_ready y0 tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns (Extra key)
input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX
(reached_trans _ _ _ _ _ _ Global VisX) Rec (Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(getter_mark_key _ x x0 field key (or_intror(or_introl eq_refl)) (proj1 Mx) Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab (Extra key)
input ctxt s0 k lower x nextstate key rv D E U Pa (reached_trans _ _ _ _ _ _ Global VisX) ClockX
(JournalAt _ x (reached_trans _ _ _ _ _ _ ToDepth (reached_trans _ _ _ _ _ _ ToCall VisX)))
Mx Addr Q0 (fun a len O=>Inc0 _ _ (Sub a len O)) Room Rec Geo PlBs BeforeTab ltac:(lia) ltac:(lia) Link EvalX Px)as(FinalX & KeepX & TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qav.declaration_base _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns (Extra key) tab key q xs b ls rt out
M Base0 Global (reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ Lex)) Auth Q Path Here Enter Run Fin Time Rec
(fun a len O=>Inc _ _ (Sub a len O)) Geo ltac:(lia) Order Sp PlBs BeforeTab ltac:(lia) Link
(fun x AtX=>JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall AtX))) RunStep (proj1 Prior)(proj2 Prior)). }
pose proof(valid_body_mutation_addr m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qc8.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=function_body guestFn_increment_nonce)in Id;subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(quiet_call_finishes_as_return u z (strlit "increment_nonce") xs _ ls rt out (proj1 Mu) ltac:(vm_compute;reflexivity) Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra key) entry z v Mu Order Outside Rec (Inc _ _ Own) Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(reached_return_time _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(reached_trans _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv (fun _ _ H0=>H0) _ VisX (Bind key Addr) Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold heap_ptr_at;rewrite(f_equal snd Same:globals call=globals after);exact Ptr) Fg
ltac:(lia) Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:has_word u(strlit "authority")key).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qav.declaration_base _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0 & _ & _ & _).
pose proof New as(_ & _ & (_ & Hi) & _).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
q xs b rt out upper key watch frame owns M Base0 (reached_trans _ _ _ _ _ _ Global Site) Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name
ltac:(lia) Outside Rec Prior Below)as(PostT & _ & KeepT).
exact(conj PostT KeepT).
Qed.

Theorem split_authorization_loop after frame:
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
joint_authorization_loop after frame ->
cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame /\
journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & _ & Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New (DataH & Rest) Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & J & _).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End QaZC.

Module QaSV.
Import Qit QaU0.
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
Import QbI QY QaK QdF QcT Qacn Qqa Qrz Qqt QeB QN Qam QbD.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QaQ Qc1 QJ1 QIt.

Definition driver_target (s:state 64 HostMemory.HostMemory) bs tx msg fence first:=
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\gas_cell s msg 32=Word ptr) \/
(creation_placement s msg /\exists key extra,gas_cell s msg 32=Word key /\
runtime_tables_owning s bs tx msg fence first extra /\owned_query 20 extra key).




Lemma reserve_driver_target (s:state 64 HostMemory.HostMemory) bs tx msg fence first (owns:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->
driver_target s bs tx msg fence first ->
exists wider:word 64->N->Prop,
runtime_tables_owning s bs tx msg fence first wider /\
(forall b len,owns b len ->wider b len) /\
((exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\gas_cell s msg 32=Word ptr) \/
(exists key,gas_cell s msg 32=Word key /\aligned 3 key=true /\w2n msg+176<=w2n key /\owned_query 20 wider key)).
Proof.
intros R [Low|(Place & key & extra & Name & T & Q)].
- exists owns;auto.
- exists(fun b len=>owns b len \/extra b len).
split;[exact(join_reservations s bs tx msg fence first owns extra R T)|split;[auto|]].
destruct(Place key Name)as(A & L).
right;exists key;refine(conj Name(conj A(conj L(conj (proj1 Q) _)))).
intros a At;destruct(proj2 Q a At)as(b & len & Claim & Cell).
exists b,len;exact(conj(or_intror Claim)Cell).
Qed.
End QaSV.

Module Qa6c.
Import QhW Qaf.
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
Import Qa9 QGU QT Qat QU QZ Qau Qaq QaB QN QQ Qdk Qaj QaC QaI Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaF QaN QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QbO QgE QpE QgH.

Import QaT QHI Qcu.
Import QbQ.
Import QcY QL2 QaZ.
Import Qbf QfP QbA.
Import QbF QeN Qbf1.

Import Qfm QdD QHz.

Import Qur Q7b QbwO Qb1 QdF Qeq QaR Qaa QG QJ Qac QmD.

Lemma ordinary_iteration_strict {F}(s t:state 64 F) k:
code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->clock t<clock s.
Proof.
intros C E W.
destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & fin & b & [= <-] & Body & B & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body B) as (mid & j & h & Select & J & Finish & H & ->).
destruct (frame_step_selection _ _ _ Select J) as [(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- pose proof(evaluate_clock _ _ _ _ Select)as Pre;change(clock mid<=clock s)in Pre.
assert (On:eval mid (Cmp NotEqual (Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1))) by (cbn [eval];rewrite D;reflexivity).
destruct (take_true_grade _ _ _ _ _ _ On Finish H) as (q & Selected & Q & _).
destruct (normal_sequence_work _ _ _ _ _ Selected Q) as (u & a & rest & Skip & A & Remaining & R & _).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct (normal_sequence_work _ _ _ _ _ Remaining R) as (z & c & d & Epi & Cost & Branch & U & _).
pose proof(call_clock_nonzero _ _ _ _ _ Epi)as Pos.
destruct (discard_returned_grade _ _ _ _ _ Epi Cost) as (vs & p & ls & sh & rv & last & g & Args & L & Run & G & -> & _).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock mid-1)in Le.
pose proof(evaluate_clock _ _ _ _ Branch)as End;change(clock fin<=clock last)in End.
change(clock fin<clock s);lia.
- pose proof(evaluate_clock _ _ _ _ Finish)as End;change(clock fin<=clock u)in End.
pose proof(call_clock_nonzero _ _ _ _ _ Call)as Pos;change(clock s<>0)in Pos.
destruct(frame_fetch_byte _ _ Call)as(byte & Byte).
destruct(frame_call_execution (frame_call_state (before_selection s) pc) u _ n C Byte Call N)as(z & q & Q & [(rv & Run & -> & _)|(exn & l & Run & Handler & _)]).
+ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
change(clock fin<=clock z)in End;change(clock fin<clock s);lia.
+ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
pose proof(evaluate_clock _ _ _ _ Handler)as L;change(clock u<=clock z)in L.
change(clock fin<clock s);lia.
Qed.

Lemma returning_active_ticks {F}(s t x:state 64 F) rv:
code s=guest_table ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
Qb1.driver_prefix s x ->enters_loop frame_guard x=true ->
clock t+2<=clock x.
Proof.
intros C E Prefix Guard.
destruct(source_work_total statement_steps driver s)as(k & K).
destruct(run_frames_trace _ _ _ _ E K)as(fin & j & Trace & _).
destruct(prefix_trace s fin x j Trace Prefix)as(n & T).
inversion T as[st Off|st y last h rest On Run Work More];subst.
- unfold enters_loop in Guard;rewrite Off in Guard;discriminate.
- pose proof(buffer_prefix_reached s x Prefix)as At.
destruct(frame_loop_enter x Guard)as(w & G & NZ & Tick).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G NZ Tick))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite E,Run in Clock;cbn[snd]in Clock.
pose proof(ordinary_iteration_strict _ _ _ (path_code _ _ C _ _ Inside) Run Work)as Lt.
change(clock y<clock x-1)in Lt;lia.
Qed.
End Qa6c.

Module QQt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBn Qy1 Qs3 QqJ QC8 Qgu QY Qbf QbF QaK Qak Qeq Qb1 QbA QQ QaR QdF Qai QaN QJ QmD QBa QaLA QN QG QaF QZS Qay QT Qav QbYZ QaO Qdv Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QaE8 Qauv QnX QaLA QbD.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QHQ QYo Qae QaH.
Definition ordinary_range_debits (start:state 64 HostMemory.HostMemory) lower:=
forall head x y,reached QG.entry_call start driver head ->
Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->past_meter head (clock y) ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
funded_pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.

Definition ordinary_range_roots (start:state 64 HostMemory.HostMemory) lower:=
forall head,reached QG.entry_call start driver head ->lower<clock head ->
metered_head(QdF.initial_frames head).


 
Import Qa6c QMf Qaf.

 
Lemma ordinary_prefix_meter s (G:S->Prop) x cut:
live_history G s x ->cut<clock x ->payment_meter_origin s cut G ->
forall Inv,payment_meter_origin s (clock x-1) Inv.
Proof.
intros Hist T Fuel Inv z P On Time _.
exact(Fuel z P On ltac:(lia) (earlier_history G s x Hist z P ltac:(lia))).
Qed.

Section Driver.
Variables (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Variables (s0:S) (k:N).
Local Abbreviation start:=(set_clock k s0).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Entry s x:=(ordinary_storage_entry start s x bs pl rows n bo arr tx log buf dir msg fence first owns G).

Definition ordinary_entries (s:S) :=
forall x,live_history G s x ->enters_loop frame_guard x=true ->lower+1<clock x ->
(forall Inv,payment_meter_origin s (clock x-1) Inv) ->Entry s x.

Theorem ordinary_meter_heads input ctxt s finish out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
mapped start ->reached QG.entry_call start driver s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(driver,s)=(Some(panSem.Return out),finish) ->lower<=clock finish ->
G s ->ordinary_entries s ->ordinary_range_roots start (lower+1) ->ordinary_range_debits start (lower+1) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros D M Root U P RunDriver EndDriver Live Build Roots Due.
assert(Block:forall x:S,G x ->local_block x).
{ intros x (((hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _) & _) & _).
exists bs;split;[exact Bs|change(w2n heap_limit)with scratchStart in Hi;lia]. }
assert(Move:history_meter_edges start s (lower+1) G (banked_buffer_head start)).
{ intros x y Pfx On Run Next Time Hist A B Prev.
exact(Due s x y Root Pfx On Run Next Time Prev). }
enough(Fuel:payment_meter_origin s (lower+1) G).
{ split;[|exact Fuel].
intros x Hist Guard Time.
pose proof(returning_active_ticks s finish x out (path_code _ _ (proj1 M) _ _ Root)
RunDriver (history_linked G s x Hist) Guard)as Tick.
exact(Build x Hist Guard ltac:(lia) (ordinary_prefix_meter s G x (lower+1) Hist ltac:(lia) Fuel)). }
intros last Past On End History.
pose proof(path_clock_bound _ _ _ _ (buffer_prefix_reached s last Past))as Limit.
pose proof(Roots s Root ltac:(lia))as Seed.
assert(Prev:past_meter s (clock last-1)).
{ refine(history_meter_cut input ctxt s0 k s (lower+1) G (clock last-1) D M Root _ _ Seed ltac:(lia) _ _ Move).
- intros p w f args b ls sh C0 S0 A E B;exact(U p w f args b ls sh C0 S0 A E ltac:(lia)).
- intros tag w sp fp S0 B;exact(P tag w sp fp S0 ltac:(lia)).
- intros x Prefix Guard Time.
pose proof(earlier_history G s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E L Succ];subst x.
+ destruct(Block s Live)as(w & WordAt & Small);exists w;exact(conj WordAt Small).
+ exact(Block b (Succ Guard)).
- intros c Le Fuel x H Guard T.
exact(proj1(proj1(proj1(Build x H Guard ltac:(lia) (ordinary_prefix_meter s G x c H T Fuel))))). }
exact(history_meter_sites s _ G Prev last Past On ltac:(lia) History).
Qed.
End Driver.
End QQt.

Module QcqM.
Import Qab Qaa.
Import Qak QaO.
Import QMl Qahm Q8w Qav Qeq Qcq Qac Qul QtK QFm Q1y Qb1 Q6W QNQ.
Import Qim.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qj2 QmQ QsA Qas Qc5 QjH QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA Qag QSd QWY QBa QoC QNY QJJ QW3 QYT Qqa Qrz Qqt Qdw QeB QaQ QN QjX QG Qaz Qdp.
Import QSp Qnh QOu.
Import QLs.
Import QLZ.
Import QMX QnG Q6W Q1y Qul QIC QOt Qmi Q8w QYS QmD Qra Qb1 Qi2 QjJ Qgu Qi0 QaN QtK Ql7 QcQ QbD Qsz QaF Qfm Qdx.
Import Qqi Q8R QQD QZF QpP Qhf QuZ Qqb QJ Qmz.
Import Qhu QYK QtJ QLb Qaii QRP QYp QGF QrJ QdJ QGf Qii QHy Qbn QgU QcX Qahn Qdl.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

 
Theorem ordinary_inflight_live input ctxt s0 k (s:state 64 HostMemory.HostMemory) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->code start=guest_table ->reached QG.entry_call start driver s ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning s bs tx msg fence first owns ->receipt_root_query s msg owns ->
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) ->
(forall child,active_child s child ->child_message_links s child msg) ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
(lower+1<=clock s ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames s)) ->
payment_meter_origin s lower L ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
input_nibble_order start pl ->under_output start driver s ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
L s ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin L s a lower ->L a ->forall ep,evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) ->
history_finish_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower ->
forall x,Qb1.driver_prefix s x ->enters_loop frame_guard x=true ->lower<=clock x ->live_history L s x /\L x.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch Nib Under SubR Init Inputs Restore.
pose proof Dispatch as Dispatch0;clear Dispatch.
assert(Dispatch:(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower))).
{ intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O.
exact(Dispatch0 a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(previous_payment_origin _ _ _ _ O)). }
assert(Map:mapped start)by exact(conj Code(declaration_domain _ _ _ D)).
pose proof(payment_pass bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
pose proof(history_creation_bindings bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s lower
D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch)as Step.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
assert(Earlier:receipt_creation_bindings start s (lower+1+1) bs tx msg fence first (payment_history L s)).
{ intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)). }
destruct(Seeds lower (N.le_refl _))as(Ready & Auth & Prologue & Seed & Light & LaunchReady & Layout & Clean).
assert(Heads:forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(proj2(history_payment_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s (lower+1) D Up Sp (fun h B=>Seeds h ltac:(lia)) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _ _ _ Earlier _)).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intro T;exact(Entry ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time (pre & Past & On & Cut & Same & Hist) Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(EarlierTime:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)
(ex_intro _ pre (conj Past(conj On(conj EarlierTime(conj Same Hist))))) Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
assert(Ext:forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x).
{ intros x0 Hist0 On0 Time0.
refine(protected_chains input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L
D At _ _ Entry (fun x Hist On Time=>proj1(proj2(Heads x Hist On Time)))
(memory_transitions input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L
D At Up Sp (N.le_trans _ _ _ Sponge Low) _ _
(remaining_from_writers start s lower bs pl rows n bo arr tx log buf msg fence first L Map Fuel _ _))
x0 Hist0 On0 Time0).
1,3:exact(proj1 Geo).
1,2:destruct Geo as(_ & A & B & C & _);lia.
- intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e & r & tail & root & stack & Exec & _ & _ & _ & _ & Buf & _).
change(placed_frame_buffer(state_frame a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold active_child in E,Active.
rewrite(f_equal (@globals 64 _) Same:globals a=globals x),E in Active;injection Active as <-;exact Buf.
- refine(dispatch_storage input ctxt s0 k s lower lower bs pl rows n bo arr tx log buf msg fence first floor owns _
D At (N.le_refl _) Up Sp Bound Geo (N.le_trans _ _ _ Sponge Low) Query0 Journal _ Heads Light LaunchReady _
(storage_from_cleanup input ctxt s0 k lower lower s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At (N.le_refl _) Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))).
+ intros z ((R & Link) & _).
exact(conj(proj1 R)(conj(runtime_subset z bs tx msg fence first _ owns (proj1 R) Sub)Link)).
+ intros x Past On Time X Hx a u op Same Path Fetch No W Call T.
exact(Pass x Past On ltac:(lia) X Hx a u op Same Path Fetch No W Call ltac:(lia)). }
assert(Chained:forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->exists ev rec tail,current_chain x ev rec tail).
{ intros x Hist On Time.
destruct(proj1(proj1(proj2(history_payment_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Step Dispatch)x Hist On Time)))
as(ev & rec & tail & root & stack & Exec & _ & Spill & _).
pose proof(proj1 Exec)as(E & Cur & _);exists ev,rec,tail;exact(conj E(conj Cur Spill)). }
assert(Stored:forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x & Past & On & Time & Same & Hist).
destruct(Chained x Hist On Time)as(ev & rec & tail & Chain).
exists((ev,rec)::tail);exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Same(Ext x Hist On Time ev rec tail Chain)). }
assert(Sites:payment_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower).
{ refine(history_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower M Own Room SubR Geo Stored Restore _ _).
- intros a Hit Names.
refine(payment_code_publications input ctxt s0 k lower frame_finish_select a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U P Nib Sponge Low Arr Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ At Hit) Room).
+ split;reflexivity.
+ destruct Under as(o & Reach & Dr);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Dr Hit)).
- refine(payment_balance_sites input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
driver s s D U P Digit Nib Sponge Low Floor Arr Under At _ Room SubR Bound Geo Empty Target _);[constructor|].
refine(payment_storage_sound bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance _
(conj Fuel(conj Step(conj Inputs Dispatch0)))).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
exact(payment_driver_history bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower M Own Room Init Sites).
Qed.
End Driver.
End QcqM.

Module Q5E.
Import Q4T.
Import Qr1 QMO Qii Qv8 QpP QMf.
Import BBCopy QaO.
Import Qaa Qac Qm9.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import Qim.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 QjH QgU QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qag QSd QWY QLb QBa QtJ QGF QoC QmD QNY QGf QJJ QW3 QYT QQD Qqa Qrz Qqt Qdw Qdx QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QSp Qnh QOu.
Import QnG QLs.
Import Qhu Qqi QLZ.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Import QCj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

 
Lemma inflight_dispatch input ctxt s0 k (s:state 64 HostMemory.HostMemory) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->code start=guest_table ->reached QG.entry_call start driver s ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning s bs tx msg fence first owns ->receipt_root_query s msg owns ->
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) ->
(forall child,active_child s child ->child_message_links s child msg) ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
(lower+1<=clock s ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames s)) ->
payment_meter_origin s lower L ->
(forall cut,lower<=cut ->payment_meter_origin s cut L ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,payment_origin L s a cut ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,cache_clear_of sel s ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin L s a cut ->cache_clear_of sel a) ->
forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
(writer_reads arr tx dir owns) x) ->
(writers_at_head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) start s lower ->
(writers_before bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) s lower lower /\
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) /\
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) /\
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) /\
(forall sel,cache_clear_of sel s ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin L s a lower ->cache_clear_of sel a).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel0 Limits Supply.
assert(Map:mapped start)by exact(conj Code(declaration_domain guestAst _ s0 D)).
assert(Block:forall x:state 64 HostMemory.HostMemory,runtime_tables_owning x bs tx msg fence first owns ->local_block x).
{ intros x(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
exists bs;split;[exact Bs|change(w2n heap_limit)with scratchStart in Hi;lia]. }
assert(After:w2n log+journal_bytes<=w2n tx)by(destruct Geo as(_ & JEnd & Gap & Rest);lia).
pose proof(N.le_trans _ _ _ Sponge Low)as Front.
assert(Facts:forall cut,lower<=cut ->payment_meter_origin s cut L ->
(writers_before bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) s lower (cut+1) ->(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) /\
(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) /\
(forall a,payment_origin L s a cut ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) /\
(forall sel,cache_clear_of sel s ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin L s a cut ->cache_clear_of sel a)).
{ intros cut Le Fuel Dispatch.
assert(Uc:unpaired_releases_from QG.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:saved_pair_words QG.entry_call start cut)
by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(BalanceAt:payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s cut).
{ intros a u op Hit Fetch Eq T Run End;exact(Balance a u op Hit Fetch Eq T Run ltac:(lia)). }
assert(DispatchAt:(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->cut<=clock b ->payment_origin L s a (cut+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op cut))).
{ intros a b op Hit Fetch Price Read Byte Case Self Height Change Run End (pre & Prefix & Guard & Tick & Same & Hist) Live Writer
wide Choice More steps dest fn args ret Route Site res z Call Flow Z.
exact(Dispatch a b op Hit Fetch Price Read Byte Case Self Height Change Run ltac:(lia)
(ex_intro _ pre(conj Prefix(conj Guard(conj Tick(conj Same Hist))))) Live Writer wide Choice More
steps dest fn args ret Route Site res z Call Flow ltac:(lia)). }
pose proof(history_creation_bindings bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc (fun h H=>Seeds h ltac:(lia)) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt (fun T=>Entry ltac:(lia)) Fuel DispatchAt)as Step.
destruct(history_payment_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc (fun h H=>Seeds h ltac:(lia)) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt (fun T=>Entry ltac:(lia)) Fuel Step DispatchAt)as(Regions & Heads).
destruct(Seeds cut Le)as(_ & _ & _ & _ & Light & LaunchReady & Layout & Clean).
assert(Uc1:unpaired_releases_from QG.entry_call start (cut+1))
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc1:saved_pair_words QG.entry_call start (cut+1))
by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(Tables:forall y,L y ->runtime_tables_owning y bs tx msg fence first owns /\
runtime_message_tables y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links y).
{ intros y ((R & Link) & _);exact(conj(proj1 R)(conj(runtime_subset y bs tx msg fence first _ owns (proj1 R) Sub)Link)). }
destruct(history_storage_motion input ctxt s0 k cut s bs pl rows n bo arr tx log buf msg fence first floor owns L
D At Uc1 Pc1 Front (proj1 Geo) After Bound Geo (fun z Pr G Time=>Fuel z Pr G ltac:(lia)) Query0 Journal Tables
Heads Light LaunchReady Regions Layout Clean)as(Packets & Buff & Writers & Motion & Steps).
assert(Every:forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x).
{ intros x Hist On T;exact(protected_chains input ctxt s0 k s (cut+1) bs pl rows n bo arr tx log buf msg fence first L
D At (proj1 Geo) After (fun B=>Entry ltac:(lia)) Packets Steps x Hist On T). }
assert(Storage:forall a,payment_origin L s a cut ->exists frames,
storage_head bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a (x & Pr & On & T & Same & Hist).
destruct(proj1(proj1(Heads x Hist On T)))as(ev & rec & tail & root & stack & Exec & _ & Spill & _).
pose proof(proj1 Exec)as(E & Cur & _).
exists (cons (ev,rec) tail).
exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Same
(Every x Hist On T ev rec tail (conj E(conj Cur Spill)))). }
assert(Moves:forall last,live_history L s last ->cut<clock last ->history_relocations s (clock last-1)).
{ refine(inclusive_prefix_relocations input ctxt s0 k s cut bs pl rows n bo arr tx log buf msg fence first L
D Map At Uc Pc Front (proj1 Geo) After Fuel Buff Motion _).
intros x Pr On Time Hist.
destruct(proj1(proj2(Heads x Hist On ltac:(lia))))as(Full & Stack & Own0 & Order).
exact(conj Full(conj Stack(conj Own0(conj Order(Every x Hist On ltac:(lia)))))). }
refine(conj Heads(conj Every(conj Storage _))).
exact(fun sel=>origin_cache_clear s cut bs pl rows n bo arr tx log buf msg fence first L sel M Storage Moves). }
assert(Build:forall cut,lower<=cut ->payment_meter_origin s cut L ->
(writers_before bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) s lower (cut+1) ->(prior_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) start s cut).
{ intros cut Le Fuel Dispatch.
destruct(Facts cut Le Fuel Dispatch)as(Heads & Every & Storage & Clear).
intros x Hist On T;split;[exact(Heads x Hist On T)|split;[exact(Every x Hist On T)|]].
exact(Limits cut Le Fuel Heads Every Storage Clear x Hist On T). }
pose proof(writer_induction bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Supply Build)as Derive.
split;[exact(Derive lower (N.le_refl _) Fuel0)|].
refine(Facts lower (N.le_refl _) Fuel0 (Derive (lower+1) ltac:(lia) _)).
intros x Past On Time;exact(Fuel0 x Past On ltac:(lia)).
Qed.
End Driver.
End Q5E.

Module Qa03.
Import QaVO.
Import QMf.
Import Qaij.
Import Qaik QYU.
Import QGF Qra.
Import QY3.
Import QNp QaY.
Import QWg.
Import QMX.
Import QbL.
Import Q9v.
Import Qj1 Q1N.
Import Qgo.
Import QQh Qov QhY QbV QFT.
Import QYA.
Import Q9w.
Import Q9c QahJ Q8S Q8b.
Import Qgk.
Import Qr9.
Import QnH QaeZ.
Import Qah3 QLs.
Import QahK.
Import QagZ.
Import Q5o QaP.
Import Qahq.
Import Q48.
Import Qahp.
Import Q47 Qaho.
Import Q28.
Import QacW Qah4 Q4c.
Import Qum.
Import Qub QDn.
Import QvV.
Import Qqz.
Import Q1o Qd0.
Import QoX.
Import QlR.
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
Import Qaw Qc1 Q2B QbG Qas Qc5 QT QU Qd5 QbX Qp7 Qap QbF QaK QbA QQ QaR QdF Qai Qer QfA QJ Qkf Qew QYK QadP QMA QtJ QmD QGf Qhu Qqa Qrz Qqt Qdw Qdx Qcn QeO QeB QaQ QN QjX QG QbD Qaz QbB Qdp.
Import Q0l QrJ QYp QQd QLb Qbn QdJ.
Import QBa QaH.
Import QpP.
Import QRP Qbf.
Import QafC QrA Qii Qae.
Import Qae1 Qafj Qagt Qae0.
Import Qde Qar Qr1 QTe QkC QcT.
Import QadD Qag0.
Import Qv8.
Import QTP.
Import Q4l.
Import QHy.
Import Q9x QYU Qqi.
Import QabQ Q35 Qam QcX.
Import Qaam.
Import Qah5 Qabn.
Import QaeN.
Import Qae2.
Import Qag1.
Import QHl QadC QMf QMO.
Import QacX Qdo Qad.
Import Q4k.
Import Qmf Qlg Qad9 Qj1 QafD.
Import QNh QLl QoC QHQ QCj Qah6.
Import Qaea.
Import QpF Qcx.
Import Qab Qaa.
Import Qak QaO.
Import QMl Qahm Q8w Qav Qeq Qcq Qac Qul QtK QFm Q1y Qb1 Q6W QNQ.
Import Qim.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qj2 QmQ QsA Qas Qc5 QjH QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA Qag QSd QWY QBa QoC QNY QJJ QW3 QYT Qqa Qrz Qqt Qdw QeB QaQ QN QjX QG Qaz Qdp.
Import QSp Qnh QOu.
Import QLs.
Import QLZ.
Import QMX QnG Q6W Q1y Qul QIC QOt Qmi Q8w QYS QmD Qi2 QjJ Qgu Qi0 QaN QtK Ql7 QcQ QbD Qsz QaF Qfm Qdx.
Import Qqi Q8R QQD QZF Qhf QuZ Qqb QJ Qmz.
Import Qhu QYK QtJ QLb Qaii QRP QYp QGF QrJ QdJ QGf QHy Qbn QgU QcX Qahn Qdl.
Import Q4T.
Import Qr1 QMO Qii Qv8 QpP QMf.
Import BBCopy QaO.
Import Qaa Qac Qm9.
Import QNp.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Import QCj Q5E.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Head.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes /\caller_table_links x) /\driver_stack_placed x.

 
Theorem ordinary_live_writers input ctxt s0 k (head:state 64 HostMemory.HostMemory) high:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start high ->saved_pair_words QG.entry_call start high ->
payment_seeds start high ->code start=guest_table ->reached QG.entry_call start driver head ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning head bs tx msg fence first owns ->receipt_root_query head msg owns ->
(root_structure (initial_frames head) ->target_stack head bs msg (initial_frames head)) ->
(forall child,active_child head child ->child_message_links head child msg) ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->balance_target_owned owns head ->
(high+1<=clock head ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)) ->
payment_meter_origin head high Live ->
input_nibble_order start pl ->under_output start driver head ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) reservation stop b len ->owns b len) ->
Live head ->covered_reads dir (w2n arr+128) (w2n tx) sel head ->cache_clear_of sel head ->
(forall p len,sel p len ->owns p len) ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
writers_at_head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high ->
(prior_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high) /\
(writers_before bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high high) /\
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
high<clock b ->payment_origin Live head a high ->Live a ->forall ep,evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->
(registered_heap ep bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes /\caller_table_links ep) ->
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns ep high) /\
history_finish_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high.
Proof.
intros D start U0 P0 Seeds HeadCode Site Digit Sponge Low Floor PL Sub Bound Geo Journal Reg Query Initial Links Empty Mhead Own Room Target Entry HeadFuel
Nib Origin SubR Init Selected ClearHead Incl Sizes SupplyAt.
assert(M:mapped start)by exact(conj HeadCode(declaration_domain _ _ _ D)).
pose proof(proj1 Geo)as Before.
assert(After:w2n log+journal_bytes<=w2n tx)by(destruct Geo as(_ & A & B & C & _);lia).
assert(Arr:w2n arr+128<=w2n tx)by(destruct Geo as(_ & _ & _ & C & _);exact C).
assert(CatalogFloor:w2n arr+128<=floor)by(destruct Geo as(_ & _ & _ & _ & C);exact C).
assert(Balance:payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(payment_balance_key_frame input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head QcX.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY (Rx & Lx).
refine(history_publication_heap input ctxt s0 k high QcX.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head QcX.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
history_setter_cells).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY (Rx & Lx).
refine(history_publication_high input ctxt s0 k high QcX.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head QcX.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:under_output start QcX.finish_body en).
{ destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
exact(proj2(payment_code_publications input ctxt s0 k high QcX.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity) LocalOrigin
(reached_trans _ _ _ _ _ _ Site Here) Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
 
assert(ReadParts:forall cut,high<=cut ->payment_meter_origin head cut Live ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,payment_origin Live head a cut ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,cache_clear_of sel head ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin Live head a (cut+1) ->cache_clear_of sel a) ->
(forall a,reached driver head frame_finish_select a ->creation_journal_names a log ->
payment_publications a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns frame_finish_select) /\
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel /\
history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:unpaired_releases_from QG.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:saved_pair_words QG.entry_call start cut)
by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(raised_transaction_cut _ _ _ Uc Pc)as(Uplus & Pplus).
assert(Sc:payment_seeds start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head QcX.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head QcX.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
history_setter_cells).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head QcX.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head frame_finish_select a ->creation_journal_names a log ->
payment_publications a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns frame_finish_select).
{ intros a Here Names.
refine(payment_code_publications input ctxt s0 k cut frame_finish_select a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl (fun p len S=>proj2(Sizes p len S))
Every (ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
start head cut Site (proj1(proj2(proj2(proj2(proj2(Sc cut (N.le_refl _)))))))
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head QcX.finish_body en ->creation_journal_names en log ->
forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->contained_word b len p ->
history_code_accounts QcX.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut QcX.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room
b len p (Incl b len Pick) Cell0 L).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M (Qav.declaration_base _ _ _ D) Site ltac:(lia) ltac:(lia) ltac:(lia) Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre & Past & On & Tick & Same & Hist).
destruct(Heads pre Hist On Tick)as((Bank & Keys) & _).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank
(payment_active_key bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:covered_reads dir (w2n arr+128) (w2n tx) owns a).
{ exact(covered_incl a dir (w2n arr+128) (w2n tx) sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut (N.le_refl _))as(_ & _ & _ & _ & _ & _ & Layout0 & Clean0).
refine(light_inputs_sound bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind
_).
exact(timed_rows_at_cleanup bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm
(prepare_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a b ep cut stop sel OwnedReads ltac:(lia) Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords
(fun en z result child0 rec parent prev EntryE =>
history_replay_event bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev
OriginA LiveA Heads Every Epi Kind EntryE)
(creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites
(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S)))) Incl
Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind
(actual_child_path a ep Done Epi Kind) Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites (fun p len S=>proj1(proj2(Sizes p len S))) Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Incl Site Bound Geo Heads
(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo (N.le_trans _ _ _ Sponge Low) Query Empty Heads
(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub (proj1 M) Fuel (proj1(proj2(proj2(proj2(proj2(Sc cut (N.le_refl _))))))) Heads Incl (fun p len S=>proj2(Sizes p len S)) Stored (ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Uc Pc Site (N.le_trans _ _ _ Sponge PL) CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
exact(conj PublishSites(conj LocalFinish Reads)). }

assert(ReadAt:forall cut,high<=cut ->payment_meter_origin head cut Live ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,payment_origin Live head a cut ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,cache_clear_of sel head ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin Live head a cut ->cache_clear_of sel a) ->
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel /\
forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
covered_reads dir (w2n arr+128) (w2n tx) sel x).
{ intros cut Le Fuel0 Heads0 Every Stored ClearCache.
destruct(ReadParts cut Le Fuel0 Heads0 Every Stored
(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a (previous_payment_origin _ _ _ _ O)))as(_ & Finish & Reads).
split;[exact Finish|].
intros x Hist On T.
exact(history_live_limit Live head dir (w2n tx) cut (w2n arr+128) sel Mhead Selected
(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads) x Hist On ltac:(lia)). }
pose proof(inflight_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high
D U0 P0 Seeds HeadCode Site Digit Sponge Low Floor PL Sub Bound Geo Journal Reg Query Initial Links Empty Mhead Own Room Target Balance Entry HeadFuel)as Build.
destruct Build as(Dispatch & Heads & Every & Stored & ClearCache);[|exact SupplyAt|].
{ intros cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T.
destruct(ReadAt cut Le Fuel0 Heads0 Every Stored ClearCache)as(_ & Reads).
pose proof(Reads x Hist On T)as Read.
split;[exact(covered_incl x dir (w2n arr+128) (w2n tx) sel owns Incl Read)|].
exists sel;split;[exact Read|split;[|exact Incl]].
exact(ClearCache sel ClearHead Sizes x
(ex_intro _ x(conj(history_linked _ _ _ Hist)(conj On(conj T(conj eq_refl Hist)))))). }
destruct(ReadAt high (N.le_refl _) HeadFuel Heads Every Stored ClearCache)as(LocalFinish & Reads).
split.
{ intros x H O T;refine(conj(Heads x H O T)(conj(Every x H O T)_)).
pose proof(Reads x H O T)as Read.
split;[exact(covered_incl x dir (w2n arr+128) (w2n tx) sel owns Incl Read)|].
exists sel;split;[exact Read|split;[|exact Incl]].
exact(ClearCache sel ClearHead Sizes x
(ex_intro _ x(conj(history_linked _ _ _ H)(conj O(conj T(conj eq_refl H)))))). }
split;[exact Dispatch|split].
- intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
refine(proj2(LocalFinish a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre & Past & On & Tick & Same & Hist).
exact(covered_same _ _ _ _ pre a Same (Reads pre Hist On Tick)).
- intros a b AtFinish Done E Cost (pre & Prefix & On & Time & Frame & Past) _ ep Epi TimeEp frames Storage.
exact(history_limit_same pre a dir _ Frame (covered_limit _ _ _ _ _ (Reads pre Past On Time))).
Qed.
End Head.
End Qa03.

Module QaZD.
Import QQd Qr1 Qv8 QMf QpP.
Import Q38.
Import Qbn Qaw.
Import QaF5 QCj Qm9.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import Qim.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 QjH QgU QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qag QSd QWY QLb QBa QtJ QGF QoC QmD QNY QGf QJJ QW3 QYT QQD Qqa Qrz Qqt Qdw Qdx QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QSp Qnh QOu.
Import QnG QLs.
Import Qhu Qqi QLZ.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QQt QaE8 QnX QCj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QcqM Qa03 QWh QVa QUQ QU0 QrJ QdJ.
Section Head.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes /\caller_table_links x) /\driver_stack_placed x.

Theorem ordinary_live_entry input ctxt s0 k (head:state 64 HostMemory.HostMemory) high:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start high ->saved_pair_words QG.entry_call start high ->
payment_seeds start high ->code start=guest_table ->reached QG.entry_call start driver head ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning head bs tx msg fence first owns ->receipt_root_query head msg owns ->
(root_structure (initial_frames head) ->target_stack head bs msg (initial_frames head)) ->
(forall child,active_child head child ->child_message_links head child msg) ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->balance_target_owned owns head ->
(protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)) ->
payment_meter_origin head high Live ->
input_nibble_order start pl ->under_output start driver head ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) reservation stop b len ->owns b len) ->
Live head ->covered_reads dir (w2n arr+128) (w2n tx) sel head ->cache_clear_of sel head ->
(forall p len,sel p len ->owns p len) ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->high<clock x ->
forall Inv,ordinary_storage_entry start head x bs pl rows n bo arr tx log buf dir msg fence first owns Inv.
Proof.
intros D start U P Seeds Cstart At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 Fuel Nib Under SubR Init Cover ClearSel Incl Sizes last Prefix On Tick Inv.
assert(Uy:unpaired_releases_from QG.entry_call start(high))
by(intros p0 s1 f args b ls sh A B C E T G;exact(U p0 s1 f args b ls sh A B C E ltac:(lia)G)).
assert(Py:saved_pair_words QG.entry_call start(high))
by(intros tag s1 sc fr A T B C;exact(P tag s1 sc fr A ltac:(lia)B C)).
assert(Balance:payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns head(high)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(payment_balance_key_frame input ctxt s0 k(high)bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a u op D Uy Py H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _ (conj Code(declaration_domain _ _ _ D):mapped start) At)as Mapped0.
assert(Handlers:writers_at_head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)).
{ refine(history_handler_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)Mapped0
(history_tstore_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D
(conj Code(declaration_domain _ _ _ D)) At eq_refl SubR H17 H8 H9
(history_log_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)D
(conj Code(declaration_domain _ _ _ D)) At Uy Py
(history_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D
Under Uy Py Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(ordinary_live_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns sel input ctxt s0 k head(high)
D Uy Py (fun h B=>Seeds h ltac:(lia)) Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 (fun _=>H19)
Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Prior & Dispatch & Inputs & Restore).
 
destruct(raised_transaction_cut _ _ _ Uy Py)as(Uz & Pz).
assert(Keep:forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->high+1<=clock x ->
live_history Live head x /\ (registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation(w2n stop-w2n reservation) /\caller_table_links x) /\driver_stack_placed x).
{ intros x0 Px Ox Tx.
refine((ordinary_inflight_live bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns input ctxt s0 k head(high+1)
D Uz Pz (fun h B=>Seeds h ltac:(lia)) Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _ (fun _=>H19)
_ _ Nib Under SubR Init _ _ x0 Px Ox Tx)).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(previous_payment_origin _ _ _ _ O)
Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(previous_payment_origin _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr & St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(previous_payment_origin _ _ _ _ O)La ep Epi ltac:(lia)). }
destruct(Keep last Prefix On ltac:(lia))as(H & L).
destruct(Prior last H On ltac:(lia))as((Bank & Pack & Target & Journal) & Store & _ & Read).
exact(conj(conj Bank(conj Pack(conj Target(fun Pr _=>Journal Pr L))))(conj Store(conj H11 Read))).
Qed.
End Head.
End QaZD.

Module Qaoa.
Import Qit QaU0.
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
Import QbI QY QaK QdF QcT Qacn Qqa Qrz Qqt QeB QN Qam QbD.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QaSV.
Lemma ordinary_target_seed {F}(s:state 64 F) bs msg (owns:word 64->N->Prop):
(forall ev,active_child s ev ->gas_cell s ev 112=Word msg) ->
((exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\gas_cell s msg 32=Word ptr) \/
(exists key,gas_cell s msg 32=Word key /\aligned 3 key=true /\w2n msg+176<=w2n key /\owned_query 20 owns key)) ->
w2n msg+40<=scratchStart ->
owns (n2w 88:word 64)(w2n bs+80-88) ->
receipt_root_query s msg owns /\
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) /\
balance_target_owned owns s.
Proof.
intros Ptr [(key & Low & High & Name)|(key & Name & A & Beyond & Query)] Fit Area.
2:{ split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intro Root;exact(target_stack_seed (initial_frames s) bs msg Root Ptr (ex_intro _ key(conj Name(conj A Beyond)))).
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))). }
assert(Query:owned_query 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a (j & J & ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold contained_word;rewrite(query_cell_address key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intros(e & r & E & R & Tag) ev rec tail (X & Y & Ch).
rewrite E in X;injection X as <-;rewrite R in Y;injection Y as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root (initial_frames s) e r Tag))as Eq.
injection Eq as ->.
apply target_frames_cons;split.
+ left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+ intros [|i pre] p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
Import Q38.
Import Qbn Qaw.
Import QaF5 QCj Qm9.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import Qim.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 QjH QgU QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qag QSd QWY QLb QBa QtJ QGF QoC QmD QNY QGf QJJ QW3 QYT QQD Qqa Qrz Qqt Qdw Qdx QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QSp Qnh QOu.
Import QnG QLs.
Import Qhu Qqi QLZ.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QQt QaE8 QnX QCj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QWh QVa QUQ QU0 QrJ QdJ.
Import Qarp QTe QkC Qde Qar QpM Qii QaDl Qauv Q5Y Q5X Qr1.
Import QaZD QMf QTP QlR QaQ5.
Section Driver.
Variables (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Definition ordinary_reservation_inputs (start s:S) :=
history_read_limit s dir (w2n tx) /\message_warm_order s msg /\
caller_table_links (initial_frames s) /\cache_read_layout s dir /\
(forall ev,active_child s ev ->gas_cell s ev 112=Word msg /\child_message_links s ev msg /\cell_nat s ev 16=0) /\
driver_target s bs tx msg fence first /\
protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames s) /\
ordinary_range_roots start (lower+1) /\ordinary_range_debits start (lower+1).

Theorem reserved_active_heads input ctxt s0 k (s t:S) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->under_output start driver s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->w2n(block_key_address bs)+64<=w2n arr+128 ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_reservation_inputs start s ->
exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) /\
GW start wide s /\
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct Init as(Limit & Warm & Links & Cache & Fields & Dest & Entry & Roots & Due).
destruct(history_reservation_seed s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(proj1 Live) Limit Warm (proj2(proj2(proj2(proj2 Bounds)))))as(hp & parts & records & zones & index & Hptr & Max & Frozen & Group & Span).
set(base:=fun b len=>owns b len \/ (directory_read_piece s hp dir parts records zones b len \/instance_segments index b len)).
destruct(reserve_driver_target s bs tx msg fence first base Group Dest)as(wide & Wide & Incl & TargetSeed).
assert(Cover:covered_reads dir (w2n arr+128) (w2n tx) wide s).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(Incl b len (or_intror Q))(Span b len Q)). }
assert(W:GW start wide s)by exact(conj(conj Wide(proj2(proj1 Live)))(proj2 Live)).
assert(Base:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len)
by(intros b len R;apply Incl;left;exact(Protect b len R)).
pose proof Wide as(h & _ & _ & _ & _ & _ & Hi & BT & _ & _ & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bds).
change(w2n heap_limit)with scratchStart in Hi.
assert(Area:wide (n2w 88:word 64)(w2n bs+80-88)).
{ apply Base;left;left;left;right;right;right;right;right;split;reflexivity. }
destruct(ordinary_target_seed s bs msg wide (fun e E=>proj1(Fields e E)) TargetSeed ltac:(lia) Area)
as(QueryW & Initial & Target).
assert(Stack:driver_stack_placed (initial_frames s)).
{ destruct(proj1(proj1 Entry))as(ev & rec & tail & root & stack & (Start & _ & e & r & Act & C & Fr & Lo & Hi0 & _) & _).
pose proof Start as(A' & C' & _).
unfold active_child in Act,A';rewrite Act in A';injection A' as <-.
rewrite C in C';injection C' as <-.
exists e,r;exact(conj Fr(conj Lo(conj Hi0 Start))). }
set(sel:=selected_cache_reads s (w2n tx) wide).
pose proof(select_cache_reads s dir (w2n arr+128) (w2n tx) wide Cover Cache)as Selected.
assert(Sizes:forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx).
{ intros p len Z;destruct(Bds p len (proj1 Z))as(Lp & Sz & _).
exact(conj Lp(conj Sz(proj1(proj2 Z)))). }
exists wide;refine(conj (fun b len Own=>Incl b len (or_introl Own))(conj Base(conj W _))).
refine(ordinary_meter_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s0 k input ctxt s t rv
D M At U P Run Cut W _ Roots Due).
intros x H O T Fuel.
pose proof Bounds as(BL & LB & BA & AT & AF).
set(cut:=clock x-1).
assert(Le:lower<=cut)by(unfold cut;lia).
assert(Up:unpaired_releases_from QG.entry_call start cut)
by(intros p y f args b ls sh C0 S0 A0 E B0;exact(U p y f args b ls sh C0 S0 A0 E ltac:(lia))).
assert(Sp:saved_pair_words QG.entry_call start cut)
by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
refine(ordinary_live_entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide sel
input ctxt s0 k s cut D Up Sp (fun high Le0=>Seeds high ltac:(lia)) (proj1 M) At Digit Sponge Low ltac:(lia) ltac:(lia)
(fun b len R=>Base b len(or_introl R)) Bound Bounds Journal Wide QueryW Initial
(fun e E=>proj1(proj2(Fields e E))) (fun e E=>proj2(proj2(Fields e E))) Map
(Base _ _ (or_intror(conj eq_refl eq_refl))) Room Target Entry (Fuel _) Nib Out Base
(conj(conj(proj1 W)(caller_table_links_frame (initial_frames s) s eq_refl Links))
(registered_stack_frame (initial_frames s) s eq_refl Stack)) Selected
(selected_cache_clear s (w2n tx) wide) (fun b len R=>proj1 R) Sizes
x (history_linked _ _ _ H) O ltac:(unfold cut;lia) _).
Qed.

Theorem ordinary_reserved_return input ctxt s0 k (s t:S) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->under_output start driver s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->w2n(block_key_address bs)+64<=w2n arr+128 ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~settled_root_entry s ->~matched_empty_root s ->ordinary_reservation_inputs start s) ->
(forall wide:word 64->N->Prop,
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(~settled_root_entry s /\~matched_empty_root s))as[(A & B)|Skip].
2:{ refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Room s t rv Map Live _ Run Cut).
intros A B;exact(False_rect _ (Skip(conj A B))). }
destruct(reserved_active_heads input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut (Init A B))
as(wide & _ & Base & W & Heads).
refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Base _ _ (or_intror(conj eq_refl eq_refl))) Room s t rv Map W _ Run Cut).
intros _ _;exact(Sites wide Base Heads).
Qed.
End Driver.
End Qaoa.

Module QbOe.
Import QJ1.
Import QjX Q1d Qnq.
Import QOn Qk0.
Import QaQ QcT.
Import Qapn QaDZ Qa7g Qac Qd5 QEh QaE QaTX Q1n Qblx.
Import Qa4z QPY QafL QLk QacU Qag.
Import panLang.
Import Qa3k Qa8v.
Import QIt QZ QY.
Import string.
Import mlstring.
Import QU.
Import QoJ QaWI.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaBb QaY Qwo QbS Qav Q8n QRM QMT QgP Qdw QT QG QQ QJ Qaf Qab Qad QfO Qam Qas Qaw Qbn.
Open Scope N_scope.

Import SourceSemantics.
Import Q2q Qacz Qb7 Qai QdJ Qap QaQ Qfs Qcc Qe4 Qfk Qaa Qan QbC QU Qae QbN.
Import panProps.

Import QxB QadI Qak Qhq.
Import QIa QO7 Qa97.
Import Qyk.
 
Theorem deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first (base:word 64->N->Prop) (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len /\contained_word b len a) ->
forall en mid val packet stop,let owns:=add_interval base packet stop in
creation_deploy_operand en bs tx msg fence first owns ->creation_cold_rows en tx fence ->
creation_journal_names en log ->empty_creation en msg fence ->gas_cell en msg 24=Word(n2w 0) ->
creation_placement en msg ->message_sender_region en bs tx msg fence first ->
wrapper_packet_origin start lower (function_body guestFn_account_deployable) en msg packet ->
reached QG.entry_call start (function_body guestFn_account_deployable) en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
creation_journal_seed mid bs tx log msg fence first owns /\
(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Low Included Covered en mid val packet stop owns (KeyRegion & Target) InitialStorage InitialNames Env Zero Loc SenderSeed Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct KeyRegion as(key & previous & Addr & Gr0 & Q0).
destruct(sender_and_operand en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)
as(extra & sender & Gr & Operand & SenderCell & SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [->|[->|[Field|[->| ->]]]];[lia|lia|exact(environment_word_bounds en msg fence a (proj1 Env) Field)|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:creation_cold_rows mid tx fence /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _ (ex_intro _ key(conj Addr Operand)) _ (conj Gr (proj2 Init)) InitialStorage).
{ intros b len [B|B];left;[left;now apply Included|now right]. }
split.
{ apply(deployable_read_setters en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen (path_mapped _ _ _ _ M Root)).
- intros b len [B|B];left;[left;now apply Included|now right].
- intros a [W|Fields].
+ destruct(Covered a W)as(b & len & R & C);exists b,len;split;[left;now left|exact C].
+ exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet (w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
destruct Broad as(AfterStorage & (Final & Cat) & Keep);split;[|intros a W;exact(Keep a(or_introl W))];split.
2:{ split;[|split;[apply(empty_creation_frame en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(creation_placement_keep en mid msg (Keep _ (or_intror(or_introl eq_refl))) Loc)|];exists sender,wide;split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(creation_journal_run (function_body guestFn_account_deployable) en mid _ log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold gas_cell;rewrite(Keep _ (or_intror(or_introl eq_refl)));exact(Target key Addr).
Qed.
End QbOe.

Module QaR1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhU Ql2 Qq9 QmF QZ QqE Qc9 Qac QbL QkL QN Qam Qar Qh1 Qok Qad QbV Qdo.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qcx QkF QkM Qew QaH QaQ.

Import QmB Qah QaW QU Qkr ProtectedGlobal QaeC QQ QY Qdh Qap.
Import pan_commonProps.


Import Q8T QyN Qang.
Import list.


Import QaAt QanV Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QpM Qli Q4B QW2 Qaw Qas Qco Qbn Qbk Qkf QaE.


Import Qxu.
Import QF0 Qan Qag Qae.
Section Cache.
Variables (start:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Lemma exit_heap (s:S):P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & h & _ & _ & _ & H & A & L & _).
exists h;auto.
Qed.

Lemma exit_transfer (s t:S) hp: mapped s ->table_heap_frame s t hp hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Proof.
intros _ Frame W (w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Tables as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(live_placed_at_open s t bs hp hp w q Frame ltac:(lia) W L Placed)as(NewQ & PQ).
exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(owning_heap_frame s t bs tx msg fence first _ hp hp Tables Frame)))))))).
Qed.

Lemma exit_move (s t:S):mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Proof.
intros M E D B Live;destruct(exit_heap s Live)as(h & H & A & L).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
refine(exit_transfer s t h M _ _ Live);[constructor|now rewrite Gl].
all:try assumption;try now rewrite Gl.
- unfold heap_ptr_at;now rewrite Gl.
- exact(conj(N.le_refl _)L).
- intros;now rewrite Mem.
Qed.

Lemma exit_ev (s:S) val:mapped s ->P s ->P(set_global(strlit "ev")val s).
Proof.
intros M Live;destruct(exit_heap s Live)as(h & H & A & L).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")val s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(exit_transfer s _ h M);[|apply Names;discriminate|exact Live].
constructor;[exact H|unfold heap_ptr_at;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)L)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
End Cache.
End QaR1.

Module QcF7.
Import QY Qhx.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qay7 QoJ QacU QavX QwV QaL Qjr Qcz QcZ QyM QeO QajH QcN QHC QeR Qbt Qag Qac Qbl QQ QG Qab Qaa QJ Qaf Qan QbC QyL Qa4 Qaq QbS Qad Qae Qbk QN QT QU Qao QaY Qbp Qnk QnO Qbi Qat QaR.
Open Scope N_scope.

Import HostMemory.
Import QaR1 QpM QaK Qaiy QbRE Qah Qik QnR QI7 QZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_create_finish).
Local Opaque evaluate guest_table guestAst.
Section Deposit.
Variables (start s:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun x=>process_cache_exit start x bs arr tx msg fence first packet).
Local Abbreviation ws:=(fun x:S=>FLOOKUP(globals x)(strlit "ws")).

 
















End Deposit.
End QcF7.

Module Qa4K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QazV QaK Qaq QZ Qzu Qdw QaQ Qbk Qad QJ Qaf Qab Qaa QQ QG QT QN QbP Qqr QeM Qao Qa4 QfD QaW Qah ProtectedGlobal Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import HostMemory.
Import Qa1P Qli QpM QF0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma cleanup_keeps_workspace {F}(s t:state 64 F) f args p ls rt r:
mapped s ->creation_cleanup f ->QJ.entry_call s f args p ls rt ->
let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Names Enter en Run.
refine(full_globals_sound _ _ (preserves_key_sound _ 4) p _ en t _ (proj1 M) Run).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s (strlit "refill_frame_state_gas") vs [] _ One p ls rt (proj1 M) Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s (strlit "frame_halt") vs [(strlit "err",One)] _ One p ls rt (proj1 M) Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
Qed.
End Qa4K.

Module Qa3s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qa1P Qcz QJ Qaf QT QN QdM QaW QgK QXk QaK Qaj QaC QQ QG Qaa Qab Qbk Qad Qaq Qae QazV QbC Qa4 QZ QbS Qod Qd2 ProtectedGlobal QU.
Open Scope N_scope.

Import QHC Qbt Q0D QeR Qag Qac Qan QyL.
Import QacU Qa4K.
Import Qbp8.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s /\active_child s child.
Hypotheses (M:mapped start)(Fr:frame_record child)(Empty:global_word start(strlit "evm_empty")).
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->
calls_here q f args ->forall s p ls rt r z,reached root start q s ->P s ->active_child s child ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\has_word s(strlit "msg")message) ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->
finish_or_error r ->P z.

Lemma workspace_deposit_invocation q f args:List.In f deposit_calls ->calls_here q f args ->
forall s p ls rt r z,reached root start q s ->live s ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\has_word s(strlit "msg")message) ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->live z.
Proof.
intros Member Here s p ls rt r z At (Ps & Act) Named Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[|exact(active_after_deposit_call s z f args p ls rt child r (proj1 Ms)Member Enter Act Run)].
destruct(decide(f=strlit "create_finish" \/f=strlit "state_restore"))as[Exp|Other].
- exact(calls q f args Exp Here s p ls rt r z At Ps Act Named Enter Run Flow).
- assert(Helper:creation_cleanup f).
{ unfold creation_cleanup;cbn in Member;intuition congruence. }
destruct(heap s Ps)as(h & Hp & Al & Max).
destruct(creation_cleanup_frame s z f args p ls rt child r Ms Helper Enter Fr Act Run Flow h Hp Max Al)as(H & A & I).
exact(transfer (set_locals ls(dec_clock s)) z h Ms H (cleanup_keeps_workspace s z f args p ls rt r Ms Helper Enter Run) (same s (set_locals ls(dec_clock s)) eq_refl Ps)).
Qed.
Lemma workspace_deposit_plain f args:f<>strlit "create_finish" ->List.In f deposit_calls ->preserves_phrase root start live(discard_call f args).
Proof.
intros NotFinish Member;refine(mapped_invariant_check root start live (fun _=>false)(fun g=>bool_decide(g=f)) _ M _ _ _ _).
- intros s t Ms E D B (Ps & A);split;[exact(move s t Ms E D B Ps)|unfold active_child;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(workspace_deposit_invocation q f es Member Here s p ls rt r z At Live ltac:(contradiction) Enter E Flow).
- cbn [discard_call invariant_check local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma workspace_deposit_store q:(q=empty_result_store \/q=zero_result_store) ->preserves_phrase root start live q.
Proof.
intros Kind s r t At (Ps & Ev) E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h & H & A & Max).
destruct(placed_result_store s t q child h r Ms Ev Fr (reached_global_word _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm & G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|exact Ps]|unfold active_child;now rewrite G].
Qed.
Theorem workspace_placed_deposit_catch:forall s r t,reached root start deposit_catch_call s ->live s ->has_word s(strlit "msg")message ->
evaluate(deposit_catch_call,s)=(r,t) ->launch_flow r ->live t.
Proof.
assert(SameLive:forall s t,state_frame t=state_frame s ->live s ->live t).
{ intros s t E (Ps & A);split;[exact(same s t E Ps)|].
change(active_child(state_frame t)child);rewrite E;exact A. }
unfold deposit_catch_call;apply(scoped_handled_call root start live SameLive (fun s=>has_word s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(workspace_deposit_invocation deposit_catch_call (strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl) s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply preserves_seq.
+ apply workspace_deposit_plain;[discriminate|cbn;tauto].
+ apply workspace_deposit_plain;[discriminate|cbn;tauto].
+ apply workspace_deposit_plain;[discriminate|cbn;tauto].
+ apply workspace_deposit_store;now left.
+ apply workspace_deposit_store;now right.
Qed.
End Catch.
End Qa3s.
