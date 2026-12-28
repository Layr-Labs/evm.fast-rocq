From Candidate Require Import ProofBatch0004 ProofBatch0043 ProofBatch0071 ProofBatch0014 ProofBatch0022 ProofBatch0086 ProofBatch0095 ProofBatch0054 ProofBatch0009 ProofBatch0000 ProofBatch0057 ProofBatch0066 ProofBatch0027 ProofBatch0005 ProofBatch0041 ProofBatch0047 ProofBatch0012 ProofBatch0094 ProofBatch0114 ProofBatch0103 ProofBatch0111 ProofBatch0055 ProofBatch0078 ProofBatch0080 ProofBatch0089 ProofBatch0013 ProofBatch0084 ProofBatch0056 ProofBatch0035 ProofBatch0045 ProofBatch0001 ProofBatch0063 ProofBatch0062 ProofBatch0036 ProofBatch0023 ProofBatch0042 ProofBatch0015 ProofBatch0067 ProofBatch0092 ProofBatch0016 ProofBatch0007 ProofBatch0085 ProofBatch0091 ProofBatch0098 ProofBatch0102 ProofBatch0079 ProofBatch0101 ProofBatch0097 ProofBatch0100 ProofBatch0099 ProofBatch0090 ProofBatch0081 ProofBatch0082 ProofBatch0083 ProofBatch0024 ProofBatch0058 ProofBatch0018 ProofBatch0077 ProofBatch0074 ProofBatch0052 ProofBatch0044 ProofBatch0046 ProofBatch0076 ProofBatch0075 ProofBatch0073 ProofBatch0072 ProofBatch0059 ProofBatch0006 ProofBatch0065 ProofBatch0060 ProofBatch0096 ProofBatch0037 ProofBatch0028 ProofBatch0003 ProofBatch0093 ProofBatch0110 ProofBatch0113 ProofBatch0105 ProofBatch0107 ProofBatch0088 ProofBatch0064 ProofBatch0069 ProofBatch0026 ProofBatch0053 ProofBatch0108 ProofBatch0019 ProofBatch0020 ProofBatch0070 ProofBatch0061 ProofBatch0049 ProofBatch0109 ProofBatch0033 ProofBatch0051 ProofBatch0104 ProofBatch0008 ProofBatch0011 ProofBatch0030 ProofBatch0034 ProofBatch0038.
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
From Galette.HOL.src.list.src Require list.

Module Qcei.
Import Qae QZ QaJ Qhw.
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
Import QpE QaA Qpu QFM QbgG QaA6 Qas QY QT QU QOk QdR Qaq QaK QQ QcQ Qbz Qac QbE Qbx QaH QN Qar QaJ Qc7 QhI Qbe.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.



Import Qa9N QbIh QamY Qim Q6F Qaq1 Qaz QaUS QaQ QZ Qb2 QkB Qam QkC QzQ QbL QHG Qad.
Lemma warm_event_older {F}(s t:state 64 F)hp item addr (base limit:word 64):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->truncate_row s hp item ->
88<=w2n base ->w2n base+24<=w2n limit ->w2n limit<=w2n hp ->w2n limit<=w2n(table_address item) ->
warm_event s t (table_address item) addr ->
forall a,w2n base<=w2n a ->w2n a+8<=w2n limit ->memory t a=memory s a.
Proof.
intros M H Hi R L Gap Cap Ord [E|(en & fin & ret & Start & End & T & K & V & SetCall)] a Lo Up.
- exact(f_equal(fun x:state 64 F=>memory x a) E).
- rewrite(f_equal (@memory 64 _)End:memory t=memory fin),<-(f_equal (@memory 64 _)Start:memory en=memory s).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Start;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Start;exact H).
assert(Re:reusable_instance_ready en hp item)by exact(proj1(truncate_row_frame s en hp item Start R)).
set(X:=fun b len=>b=base /\len=w2n limit-w2n base).
assert(A:apart_from X item).
{ intros b len c n [-> ->] Seg;pose proof(reusable_segment_above_address s hp item c n (proj1 R) Seg).
unfold segment_apart;lia. }
exact(reusable_set_segment en fin hp item addr (n2w 1) ret Re He Hi Me T K V SetCall base (w2n limit-w2n base) a
L ltac:(lia) ltac:(lia) (proj1(apart_as_segments X item)A _ _ (conj eq_refl eq_refl)) ltac:(unfold contained_word;lia)).
Qed.
Lemma bal_warm_band {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck head region tab buf:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n tx ->w2n buf<=w2n tx ->
message_warm_order s msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros M Bal Addr C E (_ & _ & Bt & Tk) Gap LogEnd EndBuf (Ord & _) Base (Rt & Old).
destruct(bal_warm_regions s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c ck M Bal Addr C E _ Rt)as(more & R & Sub).
split;[exact(runtime_subset t bs tx msg fence first _ more R Sub)|].
destruct Bal as(N & Ix & LF & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & (hp & old & fresh & warm & Lay) & (fl & Rows) & Links).
pose proof Rows as(TA & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(warm_event_frame s t en z _ _ eq_refl Ft
(warm_after_event en z ev a (ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))
as Event.
pose proof Lay as(H & _ & Max & BL & TL & MF & Fst & Limit & _).
pose proof(proj2(proj2 LF))as((fl0 & Rows0) & Links0).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl0 a b (proj1(proj2 LF)) H Rows0(proj1 Links0)(proj2 Links0))as(_ & _ & _ & _ & Ra & _).
assert(Off:w2n tx<=w2n(table_address a))by(rewrite TA,(proj1 Links);lia).
pose proof(warm_event_older s t hp a _ bs tx M H Max Ra Base ltac:(lia) ltac:(lia) Off Event)as W.
intros x A;rewrite W;[exact(Old x A)| |].
all: destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qcei.

Module QduS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QdZ Qpu Q0k QaAK Qa66 QVW QFl QbIg QaA6 Qas Qel QT QU Qm6 Qpy Qav Qap QpJ QZ Qcj Qak Qmg QaE Qi5 Qa4 QbC QqL QgM QQ QcP Qa6 QcQ Qea Qab Qai Qct QJ QhL Qaa QN QpO QG Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.




Import QamY Qbtv Qcei Qa7e QaE2 Qaq1 Q6F Qaz QkC Qam Qxl Qac.
Theorem account_tail_band input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
message_warm_order h msg ->88<=w2n bs ->
let Rows:=band_state head bs tx msg fence first region tab log buf in
(ext=true ->forall en z v aa ak,
reached main sys (account_lookup_body ext) en ->guest_arenas en ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
Rows en ->startup_stack z ev rec /\Rows z) ->
Rows h ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Before After Seed Gap Bound Buf Warm Base Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Move:forall x y,state_frame y=state_frame x ->Rows x ->Rows y)by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
assert(Operand:forall x y,operand_heap x y ->Rows x ->Rows y).
{ intros x y (G & Dom & Byte & Words);exact(band_low head x y bs tx msg fence first region tab log buf Seed (proj2 Order) Buf Dom Byte ltac:(now rewrite G) Words). }
assert(Stack:forall stmt x y fuel out,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped x ->startup_stack x ev rec ->evaluate(stmt,x)=(out,y) ->launch_flow out ->Rows x ->Rows y).
{ intros stmt x y fuel out Check Mx St RunX Flow.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel out Check Mx Fr St RunX Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ RunX)as(Dom & _ & Byte & _).
exact(band_low head x y bs tx msg fence first region tab log buf Seed (proj2 Order) Buf Dom Byte
(fun k I=>Keys k (in_or_app _ _ _ (or_intror I))) Words). }
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_ & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(Operand h t Done Init)|apply(Move l1 t F1)].
pose proof(Operand h u1 Keep1 Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(Move l2 l1 F2).
pose proof(Operand u1 u2 Keep2 Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(Operand u2 l2 Done Rows2)|apply(Move l3 l2 F3)].
pose proof(Operand u2 u3 Keep3 Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(Stack chg u3 l3 2%nat _ Cc M3 (proj1 LF3) E Lf Rows3). }
pose proof(Stack chg u3 u4 2%nat _ Cc M3 (proj1 LF3) E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2%nat None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2%nat None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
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
assert(Warm4:message_warm_order u4 msg).
{ pose proof(proj1 Init)as(hp & _ & _ & _ & _ & _ & Hi & _ & _ & _ & Mf & Fh & _).
change(w2n hp<=scratchStart)in Hi.
refine(message_warm_order_frame h u4 msg ltac:(pose proof(w2n_lt hp);lia) _ Warm).
intros x Cell;unfold contained_word in Cell.
rewrite(proj2(proj2(stack_phrase_catalog_footprint chg u3 u4 ev rec 2%nat None Cc M3 Fr(proj1 LF3) E Logic.I)) x ltac:(lia)).
destruct Keep1 as(_ & _ & _ & W1);destruct Keep2 as(_ & _ & _ & W2);destruct Keep3 as(_ & _ & _ & W3).
rewrite W3,W2,W1 by lia;reflexivity. }
pose proof(bal_warm_band u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") head region tab buf M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Seed Gap ltac:(lia) Buf Warm4 Base Rows4)as Rows5.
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
apply(Move last l3 Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys (account_lookup_body ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(Move u5 en eq_refl Rows5).
assert(HZ:startup_stack z ev rec /\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
destruct(account_band input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) (proj1(proj2(proj1(proj2(proj2 Ben))))) Sponge _
Kp Kb Kaddr (proj1 RowsE) (band_outer head en bs tab log buf Seed(proj2 RowsE)) Gap Bound Buf)as(New & Frame).
exact(conj New(band_frame_trans head en z bs tab log buf (proj2 RowsE) Frame)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(Stack T u6 last 3%nat r Ct (path_mapped _ _ _ _ Ms Next)
(startup_stack_data z u6 ev rec eq_refl (proj1 HZ)) Tail Lf
(Move z u6 eq_refl (proj2 HZ))).
Qed.
End QduS.

Module QduT.
Import QcXK.
Import Qac.
Import QcmT QWp Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qpu QcmU QaAK QaAh QaO5 QFl QT Qap QpJ QaT Qak QaE QqL Qef QQ Qa6 QcQ QbO QjA Qab Qai QJ QaY Qaa QN QEg QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Import QduS QamY Qa7e Q6F QkC.
Theorem band_balance_dispatch input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order s msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Before After KeyGap Init Fetch Call Seed LogBuf EndBuf Warm Base Old.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y [F|(_ & Dom & ByteEq & Keys & _)] Words Start.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Start).
- exact(band_low head x y bs tx msg fence first region tab log buf Seed (proj2 Order) EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(placed_rows_dispatch Q Keep main sys s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(account_tail_reads input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty). }
destruct Post as(aa & ak & _ & Jy & Ly & Iy).
split;[|split;[|exact(proj1 Ly)]].
2:{ pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Old)as Ih0.
assert(Wh:message_warm_order h msg)by(change(message_warm_order(state_frame h)msg);rewrite Eq;exact Warm).
destruct Kind as[->|[->| ->]].
- exact(account_tail_band input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base ltac:(discriminate) Ih0).
- exact(account_tail_band input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base ltac:(discriminate) Ih0).
- refine(account_tail_band input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base _ Ih0).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(size_read_band input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' head region tab buf
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Seed LogBuf EndBuf Rows).
}
destruct Kind as[->|[->| ->]].
- exact(account_tail_rows input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After ltac:(discriminate) Bh).
- exact(account_tail_rows input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After ltac:(discriminate) Bh).
- refine(account_tail_rows input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(size_read_rows input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' floor kbuf address lo items
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Rows).
Qed.
End QduT.

Module QcXL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbiS QlA Qbqd Qcx QFM Q1J QKV Qabj QbiX QaoS QaB0 QhY QbbB QTN Q7v QqJ QQg QasX QzI Qamj Qbs2 Qa5P Qbk9 QWX QbnM Qbtd QaXR Qbla QbgL Qbe5 Qavx QbgM Qbk8 Qagn QbiV QbnL QbkX Qbql QrK Q1g QaJ7 Qbqs Qgu Qas QY QT Qav QMy QfD QhB QiD Qiy Qap QdR QaT QZ Qbf QcY QaK Qak Qtm QaE Qp9 Qlo QqL QQ QbO Qpg Qab Qai QJ Qac Qaa QN QG Qaz Qgo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.

Import QcDu QbAL QamY Q6F Qaz QaO.
Import ListNotations.

Import QduT QkC.
Theorem band_balance_step input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order s msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
(ws & item & items & Work & _ & Placed & Loc & Prefix & _ & Rows) Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
exact(band_balance_dispatch input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first (n2w 0) address lo items head region tab buf
D Kind Root Site U P Time Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call).
Qed.

Theorem band_without_balance input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
message_warm_order x msg ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
88<=w2n bs ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_pending [49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Warm Before After Layout Sep Bank Live Base Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=49 \/w2n op=63 \/w2n op=59))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|[E|[E|Bad]]];[apply Ne;left;auto|apply Ne;right;left;auto|apply Ne;right;right;auto|contradiction]. }
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(band_balance_step input ctxt s0 k sys en u (w2n op) lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D Kind Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After KeyGap
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
Fetch Call Seed LogBuf EndBuf _ Base Ia).
change(message_warm_order(state_frame en)msg);rewrite Eq;exact Warm.
Qed.
End QcXL.

Module QbIX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu QaAK QZ7 QbgB QJb QN3 QVW QFl QbIg QaA6 Qnc Qas Qel QY QU Qav QpJ Qkp Qcj Qcq Qak Qmg QaE Qa4 QbC QqL QgM QQ QcP QcQ Qea Qab Qai QJ Qac Qag Qbx Qaa QN QG Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import Qct Qa7e QamY Q6F Qcei Qaz QkC Qa6 Qaq Qxl Qam Qel.
Lemma band_operand {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
operand_heap x y ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf (G & Dom & Byte & Words).
exact(band_low head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Dom Byte ltac:(now rewrite G) Words).
Qed.
Lemma band_stack {F} stmt(x y:state 64 F) ev rec fuel out head bs tx msg fence first region tab log buf:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped x ->frame_record ev ->
startup_stack x ev rec ->evaluate(stmt,x)=(out,y) ->launch_flow out ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf Check Mx Fr St RunX Flow.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel out Check Mx Fr St RunX Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ RunX)as(Dom & _ & Byte & _).
exact(band_low head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Dom Byte
(fun k I=>Keys k (in_or_app _ _ _ (or_intror I))) Words).
Qed.
Theorem copy_charge_band input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order h msg ->88<=w2n bs ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
band_state head bs tx msg fence first region tab log buf h ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\band_state head bs tx msg fence first region tab log buf t /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\band_state head bs tx msg fence first region tab log buf u /\(len_aligned h ev ->metered_stack h u ev rec) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Before After Seed LogBuf EndBuf Warm0 Base Ord KeyGap Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:len_aligned h ev ->metered_stack h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(copy_binding_reads h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|];split;[exact(band_operand head h t bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf H Rows)|intro Al;exact(metered_fields h h t ev rec (Gh Al) (proj1(proj1(proj1(proj2 Done)))) K)]. }
pose proof(band_operand head h u3 bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf H3 Rows)as Rows3.
assert(G3:len_aligned h ev ->metered_stack h u3 ev rec)
by(intro Al;exact(metered_fields h h u3 ev rec (Gh Al) (proj1(proj1(proj1(proj2 B3)))) K3)).
assert(Fee:checked_effects(effect_function metered_call 2)copy_charge=true)by(vm_compute;reflexivity).
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ exact(band_state_frame head l3 t bs tx msg fence first region tab log buf F3 (band_stack copy_charge u3 l3 ev rec 2 _ head bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf Cc M3 Fr (proj1 LF3) E Lf Rows3)). }
intro Al;apply(metered_data h l3 t ev rec (f_equal (@memory_globals _) F3)).
exact(metered_chain h u3 l3 ev rec (G3 Al)(metered_phrase copy_charge u3 l3 ev rec 2 _ Fee M3 Fr Gap (proj1(G3 Al)) E Lf)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(band_stack copy_charge u3 u4 ev rec 2 _ head bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf Cc M3 Fr (proj1 LF3) E Logic.I Rows3)as Rows4.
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
assert(Warm4:message_warm_order u4 msg).
{ pose proof(proj1 Rows)as(hp & _ & _ & _ & _ & _ & Hi & _ & _ & _ & Mf & Fh & _).
change(w2n hp<=scratchStart)in Hi.
refine(message_warm_order_frame h u4 msg ltac:(pose proof(w2n_lt hp);lia) _ Warm0).
intros x Cell;unfold contained_word in Cell.
rewrite(proj2(proj2(stack_phrase_catalog_footprint copy_charge u3 u4 ev rec 2%nat None Cc M3 Fr(proj1 LF3) E Logic.I)) x ltac:(lia)).
exact(proj2(proj2(proj2 H3)) x ltac:(lia)). }
pose proof(bal_warm_band u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") head region tab buf
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5 Seed KeyGap ltac:(lia) EndBuf Warm4 Base Rows4)as Rows5.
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
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(metered_fields h u4 u5 ev rec _ (proj1(proj1 I5)) ltac:(intros i I;apply High5;lia)).
exact(metered_chain h u3 u4 ev rec (G3 Al)(metered_phrase copy_charge u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1(G3 Al)) E Logic.I)).
Qed.
End QbIX.

Module QduU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qpu QFl Qah Qig QIF QpJ Qcq QEs QaE QQ QcQ QqO QJ QaMA QN QeH QG Qad Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import QamY Qa7e QbIX Q6F Qa6 Qlp.
Example expand_catalog_frame:List.Forall expand_keeps_global catalog_opcode_keys.
Proof. repeat (apply Forall_cons;[unfold expand_keeps_global;split;vm_compute;reflexivity|]);constructor. Qed.

Lemma copy_expand_band {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv head region tab buf:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached QG.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
outer_seed head bs tab ->storage_key_order bs tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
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

intros Seed Ord EndBuf Rows.
refine(band_low head x t bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf Dom Be _ Low Rows).
intros key I;destruct(proj1(Forall_forall _ _)expand_catalog_frame key I)as(Closed & Ok).
exact(run_keeps_key key expand_member Closed (expand_body,u) (proj1 M) Ok _ t Body).
Qed.
End QduU.

Module QduV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qpu QZ7 QcSv Qa8b QbnE Qa5F Qcb9 Qa1L QJb QN3 QFl Qas QT QU Qpy Qig Qap QpJ Qkp QZ Qcq Qak QEs QaE Qa4 QQ Qa6 QcQ Qab Qai QJ QaY Qac Qag Qbx Qaa QN QbiI QG QgD Qaz Qao Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import QamY Qa7e QbIX Q6F Qa6 Qlp.
Import QcXK QduU QkC.
Theorem copy_lookup_band input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let fb:=function_body guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order h msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf h ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\band_state head bs tx msg fence first region tab log buf t /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen fb h ev(strlit "warm_after_charge") /\writer_seen fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h copy_after_code u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\band_state head bs tx msg fence first region tab log buf u /\(len_aligned h ev ->metered_stack h u ev rec) /\
evaluate(copy_after_code,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Seed LogBuf EndBuf W0 Floor Rows Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(copy_charge_band input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D Root Buf Bh U P Before After Seed LogBuf EndBuf W0 Floor Order KeyGap Rows Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & RowsX & Gx & Addr & Rx & F)].
{ left;exact Done. }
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
pose proof(copy_expand_band start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv head region tab buf
C Hit M Bx Bf Ba Ent Eval Seed Order EndBuf RowsX)as RowsY.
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
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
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
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(reached_return_time _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(ext_code_band input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D Sys CodeSite U P (N.le_trans _ _ _ Time Ct) Sponge KeyGap After Seed LogBuf EndBuf
(band_state_frame head y en bs tx msg fence first region tab log buf Frame RowsY) RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(buffered_code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys (reached_trans _ _ _ _ _ _ At In) U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az & Keep & aa & ak & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof Ben as(_ & _ & ((_ & _ & _ & Stack) & _) & Ix & _).
destruct(reached_initialized_ext_frame_fields input ctxt s0 k sys en en z (ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_trans _ _ _ _ _ _ At In) (reached_root _ _) U P Time Sponge Ix Order Kaddr (or_introl(conj Hi Fit)) Stack Fr Body)as(Cells & _).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:len_aligned h ev ->metered_stack h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in *.
assert(Inside:reached QG.entry_call start expand_body dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(initialized_expansion_request start dx C Inside)as(amount & Arg & Small).
pose proof(metered_expansion start h ev rec Ms Fr Gap dx y amount rv Inside M (Gx Al)
(proj1(proj1(proj1(proj2 Bx)))) Bf Ba Arg Small Eval)as Gy.
pose proof(metered_data h y u5 ev rec (f_equal (@memory_globals _)Frame)Gy)as G5.
refine(metered_fields h u5 u ev rec G5 (proj1(proj1(proj1(proj2 Bz)))) _).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(bal_inv_frame h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(band_state_frame head z u bs tx msg fence first region tab log buf eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QduV.

Module QduW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu QaAK QZ7 Q1G QVW QFl QpA Qamw Qel QT Qxe Qa8c QpJ Qcq QaE Qa4 QbC QtC QQ QcQ Qea Qab Qct Qan QJ Qbt Qag QbE QN QpO QgD Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import QamY Qa7e QbIX Q6F Qa6 Qlp.
Import QbgF.
Lemma copy_buffer_band {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r head region tab buf:
outer_seed head bs tab ->storage_key_order bs tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->panSem.code x=guest_table ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros Seed Ord EndBuf Rows Cy (N & J & LF & LH) Buf Span En Body Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_entry_frame x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(band_operand head x z bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf (conj G(conj D(conj B Low))) Rows). }
split;[exact N|split;[exact(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(lookup_handles_heap_words x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma copy_tail_band {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r head region tab buf:
outer_seed head bs tab ->storage_key_order bs tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->mapped x ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros Seed Ord EndBuf Rows M B Buf Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_frame_buffer u ev /\band_state head bs tx msg fence first region tab log buf u).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & G);exact(conj(bal_inv_data h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(buffer_data_transfer s t ev E Fp)(band_operand head s t bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf (conj(f_equal snd E)(conj D(conj H (fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))) G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(copy_buffer_band u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o head region tab buf Seed Ord EndBuf K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy Cells)). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Rows))E Lf)as(I & _ & K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Rows))E Logic.I)as(I & _ & K).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+ exact(proj1(proj1(proj2(proj2(balance_phrase h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+ exact(band_stack copy_pc y z ev rec 3 r head bs tx msg fence first region tab log buf Seed (proj2 Ord) EndBuf CheckPC My Fr St R Lf K).
Qed.
End QduW.

Module QduX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qpu QcSw QaXI QaY6 Q1G QbgF QaAh QFl QT Qm6 Qap QpJ QaT QaK Qcq Qak Qmg QaE Qa4 QqL Qef QgM QQ Qa6 QcQ QbO QjA Qab Qai Qct Qan QJ QaY Qac Qag Qaa QN QG QgD Qaz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Import QamY Qa7e QbIX Q6F Qa6 Qlp.
Import QduV QduW QkC Qccd QaAh.
Theorem extcopy_body_band input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready h ->placed_frame_buffer h ev ->
reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_extcodecopy)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order h msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf h ->
evaluate(function_body guestFn_op_extcodecopy,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\band_state head bs tx msg fence first region tab log buf y.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(copy_lookup_band input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D Sys Site Time Order Bh Live Floor U V Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows Run Good Ty)
as[(Done & Saved & K)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & G & Tail & Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
placed_frame_buffer v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(copy_ready_span h ev rec Ms Fr Gap (proj1(proj1 J)) Bh Ready h eq_refl
(seen_journal_cells h ev (proj1 Ms) Warm Code) u Su site args v Here AtCall Bv). }
destruct(copy_tail_band u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r head region tab buf Seed Order EndBuf Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(conj(startup_stack_data last y ev rec(f_equal (@memory_globals _)Frame)St)(band_state_frame head last y bs tx msg fence first region tab log buf Frame Cl)).
Qed.

Theorem extcopy_dispatch_band input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready s ->placed_frame_buffer s ev ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order s msg ->88<=w2n bs ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Cells Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y [F|(_ & Dom & ByteEq & Keys & _)] Words Start.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Start).
- exact(band_low head x y bs tx msg fence first region tab log buf Seed (proj2 Order) EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(placed_rows_dispatch Q Keep main sys s t ev rec 60 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 8) At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as LF.
pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Rows)as Ch0.
change(reached main sys (function_body guestFn_op_extcodecopy)h)in Site.
change(evaluate(function_body guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(buffer_data_transfer s h ev(f_equal (@memory_globals _)Eq)Buf)as Bh.
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }

assert(Wh:message_warm_order h msg)by(change(message_warm_order(state_frame h)msg);rewrite Eq;exact W0).
destruct(extcopy_body_rows input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D Rh Bh Sys Site U V Time Floor Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Before KeyGap After (rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Cells) Run Good)as(Stack & Ry);refine(conj Ry(conj _ Stack)).
destruct(extcopy_body_band input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D Rh Bh Sys Site U V Time Floor Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Before KeyGap After Seed LogBuf EndBuf Wh FloorBs Ch0 Run Good)as(_ & By);exact By.
Qed.
End QduX.

Module QcXM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbiS QlA Qbqd Qcx QFM Q1J QKV Qabj QbiX QaoS QaB0 QhY QbbB QTN Q7v QqJ QQg QasX QzI Qamj Qbs2 Qa5P Qbk9 QWX QbnM Qbtd QaXR Qbla QbgL Qbe5 Qavx QbgM Qbk8 Qagn QbiV QbnL QbkX Qbql QrK Q1g QaJ7 Qbqs Qgu Qas QY QT Qav QMy QfD QhB QiD Qiy Qap QdR QaT QZ Qbf QcY QaK Qak Qtm QaE Qp9 Qlo QqL QQ QbO Qpg Qab Qai QJ Qac Qaa QN QG Qaz Qgo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.

Import QcDu QbAL QamY Q6F Qaz QaO.
Import ListNotations.

Import QduX QkC.
Theorem band_copy_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->message_warm_order s msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Ready Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
(ws & item & items & Work & _ & Placed & Loc & Prefix & _ & Rows) Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
intros Seed LogBuf EndBuf W0 FloorBs.
exact(extcopy_dispatch_band input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first (n2w 0) address lo items head region tab buf
D Ready Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows).
Qed.

Theorem band_without_copy input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
message_warm_order x msg ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
metered_head x ->88<=w2n bs ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_pending [60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Warm Before After Layout Sep Bank Live Fuel Base Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=60))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(band_copy_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After KeyGap
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
Fetch Call Seed LogBuf EndBuf _ Base Ia).
change(message_warm_order(state_frame en)msg);rewrite Eq;exact Warm.
Qed.
End QcXM.

Module QcXN.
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
Import Qp5 Qc1 QaFw QbsM Qas QcC QT Qah Qav QbHK QaH0 QHw Qap QpJ Qak QaE Qe6 QQ Qcc Qab Qai QSt Qan QJ Qcf Qaa QN Qam QG Qanf QaLc Qafd Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QamY QaE2 Q6F QbIv Qa3 Qb8 Qbe QZ Qaz QaJ QaS QY Qar Qcpd.
Theorem storage_witness_band input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Init Gap EndBuf (Own & Old).
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.

split;[exact(storage_witness_reservations input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time _ Own)|].
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=journal_bytes)by reflexivity || (vm_compute;discriminate).
assert(W:forall b len a,X b len ->contained_word b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
pose proof RM as(h & os & fs & ws & Lay).

destruct(band_outer head s bs outer log buf Init Old)as(Slot & _ & Bt & Tk).
intros a Wd;rewrite <-(Old a Wd).
destruct Wd as[Inside|[-> | -> ]].
- apply(W log (w2n fence-w2n log) a);[right;left;auto|unfold contained_word;lia|lia|lia|lia|lia].
- apply(W bs 80 (bs+n2w 32)%w);[left;left;auto| |lia|lia|lia|];
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre & tail & Pre & Last & Eold).
destruct(row_binding_member s bs block_rows pre (Build_record_table 32 20 24 32)
Pre ltac:(right;right;right;left;reflexivity))as(l & q & u & Eq & ((_ & Q) & _)).
change(gas_cell s bs 32=Word(table_address q))in Q.
assert(Addr:table_address q=outer)by congruence.
apply(W outer 88 (outer+n2w 56)%w).
+ left;right;right;right;right;exists q;split.
* exists h,os,fs,ws;split;[exact Lay|split;[exact Ext|]].
apply in_or_app;right;apply in_or_app;left;apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq;apply in_elt.
* left;auto.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ lia.
+ lia.
+ lia.
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcXN.

Module QcDw.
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
Import Qdu Qaw Qfy QaOe QaY5 Qp5 Qbbq Qc1 QmL Qa8f QaPX Qas QY QT QU Qj3 QpJ QaE QQ Qa6 Qtl Qac Qhq QN Qar Qaz QEx QaJ Qad Qbe QaS Qb2.
Import Qabi Qa8n.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qcpd QaE2 QaUS Q6F Qaq1 QE8 Qim QamY QfO Qam QZ.
Import QbD6.
Theorem storage_block_band {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result outer region:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->readable_block s bs key ->
G s ->R s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R M After Ready Before Rows K Run Init Gap EndBuf (Rx & Old).
set(X:=band_owns region bs buf)in *.
split.
{ exact(readable_storage_block_reservations head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result M After Ready Before Rows K Run X Rx). }
assert(Seed:outer_seed s bs outer)by exact(band_outer head s bs outer log buf Init Old).
intros x A0;rewrite <-(Old x A0).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(join_reservations s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).


pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(readable_block_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj Rq(conj(truncate_row_frame s en h r Entry Row)Q)). }
assert(Band:O(block_key_address bs)(receipt_region_size (block_key_address bs)(band_end buf)))by(right;right;split;reflexivity).
assert(Se:outer_seed en bs outer)by(change(outer_seed(state_frame en)bs outer);rewrite Entry;exact Seed).
destruct(mark_outer_frame en fin bs tx msg fence first tab key (n2w 1) ret outer O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (linked_mark_support en O tab key TargetE) T Key V Body Se)as(Keep & Root).
destruct Seed as(_ & _ & Bt & Tk).
rewrite(f_equal (@memory 64 _)Exit:memory t=memory fin),<-(f_equal (@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold contained_word,receipt_region_size;rewrite band_end_exact by lia;lia.
- apply(Keep _ _ _ BsR);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.

Theorem storage_mark_band {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L outer region:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
G s ->R s ->has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R M After Order Before Rows K Run Init Gap EndBuf (Rx & Old).
set(X:=band_owns region bs buf)in *.
split.
{ exact(storage_mark_reservations head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L M After Order Before Rows K Run X Rx). }
assert(Seed:outer_seed s bs outer)by exact(band_outer head s bs outer log buf Init Old).
intros x A0;rewrite <-(Old x A0).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(join_reservations s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(tab:=table_address item).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx tab key (proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 24=Word tab)by(change(gas_cell(state_frame en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:mark_slot en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:supported_mark en O tab key).
{ exact(storage_mark_support head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE (or_introl(or_introl Reg)) Order). }
assert(Band:O(block_key_address bs)(receipt_region_size (block_key_address bs)(band_end buf)))by(right;right;split;reflexivity).
assert(Se:outer_seed en bs outer)by(change(outer_seed(state_frame en)bs outer);rewrite Entry;exact Seed).
destruct(mark_outer_frame en fin bs tx msg fence first tab key (n2w 1) ret outer O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) Mark Q T Key V Body Se)as(Keep & Root).
destruct Seed as(_ & _ & Bt & Tk).
rewrite(f_equal (@memory 64 _)Exit:memory t=memory fin),<-(f_equal (@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold contained_word,receipt_region_size;rewrite band_end_exact by lia;lia.
- apply(Keep _ _ _ BsR);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
End QcDw.

Module QcXO.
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
Import QaGB QaDR QRH QkM QaFy QatU Qp5 Qc1 QmL QFl QbH8 QaQL QaDQ Qa8f QbD6 QakA QaKD Qas QT QvB QU Qba QcS Qsj QsY Qap QpJ QkO QaE QQ Qa6 Qtl QTk Qac QN Qa7 Qaz Qbv QzP Qau.
Import Qabi.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import QcDw QamY QaE2 QaUS Q6F Qaq1 QZ.
Theorem storage_prefix_band {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb outer region:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n sponge_frontier<=w2n pl ->mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
outer_seed head bs outer ->w2n log<=w2n buf ->
band_state head bs tx msg fence first region outer log buf c ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
band_state head bs tx msg fence first region outer log buf mid /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Init Bound (Own & Old).
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
assert(Pre:preserves_reservations c x1 bs tx msg fence first).
{ pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
refine(buffer_reservations c x1 (n2w 88) bs pl rows n bo arr tx log builder msg fence first Rc0
(N.le_refl 88) _ Order G1 D1 B1 (fun a _ _ W=>U1 a W)).
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia. }
assert(I:band_state head bs tx msg fence first region outer log buf x1).
{ split;[exact(Pre _ Own)|].
intros a W;change(memory z1 a=memory head a).
rewrite(U1 a);[exact(Old a W)|].
destruct Init as(_ & _ & Bt & Tk).
destruct W as[In|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
refine(storage_mark_band head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items outer region
Mx After Order Gx _ (bind_same _ _ _) Mark Init Gap Bound I).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).

- split.
+ destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
+ split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Key))as Kz.
exact(transaction_readable_block x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(readable_block_frame z1 x1 bs addr eq_refl Kz) (mapped_preserved _ _ _ _ Run1 M) (bind_same _ _ _) Mark). }
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
split.
* pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
* refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _ (bind_same _ _ _) Mark).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End QcXO.

Module Qcpf.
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
Import QRH QkM Qp5 Qc1 QmL QFl QbnB Q1e QaQL QbD6 QcTB QakA Qa64 QbIv Qas QT QU Qap QpJ QaE QjK QQ Qa6 Qtl QTk Qab Qai QSt QfH QJ Qc9 Qac Qaa QN Qa7 QG Qaz QaOg Qbv QdJ.
Import Qabi Qa8n Qa8m.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import QcXN QcXO QcDw QamY Q6F.
Theorem get_storage_band input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys read_storage_body c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf c ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys At U P Sponge NOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Init Bound EndBuf Live.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(storage_prefix_band head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb outer region
Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Init Bound Live)as(mid & last & L & End & Close & Prefix & A & Km & Cm & Gm & Rm).
refine(band_state_frame head last t bs tx msg fence first region outer log buf Close _).
pose proof(lreach_reached _ _ _ _ L)as Reached.
destruct(storage_read_split read_storage_body c mid last addr v Reached (proj1(path_mapped _ _ _ _ M Reached)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(band_state_frame head mid last bs tx msg fence first region outer log buf Frame Prefix).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(storage_block_band head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value outer region
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame mid mark bs addr Entry Km) Gk Rk K Write Init Gap Bound
(band_state_frame head mid mark bs tx msg fence first region outer log buf Entry Prefix))as Updated.
refine(band_state_frame head done_ last bs tx msg fence first region outer log buf Exit _).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(readable_block_frame mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Cut:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Cut.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
change(clock t<=clock done_)in Cut.
assert(Timed:lower<=clock done_)by lia.
refine(storage_witness_band input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v outer region D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (NOrder nib Nib) _ Read Timed Init Gap EndBuf (band_state_frame head marked before bs tx msg fence first region outer log buf Next Updated)).
+ destruct Order;lia.
+ apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact Timed.
Qed.
End Qcpf.

Module QduY.
Import Qcc QcJ Qar QaFw.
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
Import QRH QkM Qp5 Qc1 QmL QbzV Qbp7 QFl Q1e QcnE QjU Qas QY QT Qap QpJ Qaq QaE Qef QQ Qa6 Qtl QTk Qab Qai Qan QJ Qc9 Qaa QN Qa7 QG Qaz Qbv QdJ Qae.
Import Qapw Qb3Q QU.
Import Qabi QbMR QbAh.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QamY Qa7e Qcpf Q6F QZ.
Theorem sload_get_band input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf t /\G t /\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(readable_sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(T:has_word x(strlit "target")target).
{ destruct Slot as[Safe|(Top & Away)].
- exact(sload_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(sload_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(sload_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.

exact(get_storage_band input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb outer region D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time Init LBuf EndBuf (band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)).
exact(readable_beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep HeadNib InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
Qed.
End QduY.

Module QcXP.
Import Quj.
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
Import Qaw QaGB QaFy QatU Qp5 Qc1 QmL QFl QaDQ QaOf Qas QwC Qgh Qc5 QY QT QvB Qqq QcS Qsj QsY Qxc QpJ Qaq QaE QzU QQ Qa6 Qg0 Qat QaB Qac QbE Qhq QaH QN Qar Qaz Qbv QzP QaJ Qpt QaX Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

 
Import Qcei QamY Qbs9 Qa9N Q6F QZ.
Lemma storage_warm_band {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a b prior kbuf address lo items v outer region:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
216<=w2n bs ->mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G c ->R c ->evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf c ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run Init Bound EndBuf (Own & Old).
split;[exact(storage_warm_reservations head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run _ Own)|].
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[function_body guestFn_warm_storage_key body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=guest_table)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=guest_table)by exact C;rewrite Cst,skc_lookup in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(key_buffer_child_rows c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(child_access_rows_frame c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(block_key_address bs)))by(unfold x1;lk;reflexivity).
destruct(hset_entry x1 ev(block_key_address bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:table_address b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold gas_cell in Slot;rewrite Slot;reflexivity).
assert(Field:gas_cell e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(table_address b)).
{ unfold gas_cell in *;cbn[owner_record record_offset];rewrite Tb;exact(theword_cell x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)
by exact(rt_same z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(rollback_warm_members e hp fl ev msg old fresh warm a b _ Wm Gr(child_access_rows_frame z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
change(gas_cell e msg 160=Word(table_address b))in Field.
pose proof Ge as(_ & (WarmOrder & _) & _).
pose proof(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }

assert(Event:warm_event e u2 (table_address b)(block_key_address bs)).
{ right;exists e,u2,v2;exact(conj eq_refl(conj eq_refl(conj T(conj K(conj V Run2))))). }
assert(High:w2n tx<=w2n(table_address b)).
{ destruct WarmOrder as(A & B).
unfold load_table in B;unfold gas_cell in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(table_address b))in B;lia. }
pose proof Layout as(_ & _ & _ & _ & _ & _ & MF & FH & _).
pose proof(warm_event_older e u2 hp b _ bs tx Me Hp Lim Tb2 ltac:(lia) ltac:(lia) ltac:(lia) High Event)as W.
destruct Init as(_ & _ & Bt & Tk).
intros x A0;rewrite(f_equal (@memory 64 _) Final:memory (leave_local c u1(strlit "k"))=memory u2).
rewrite W;[change(memory z1 x=memory head x);rewrite(U1 x);[exact(Old x A0)|]| |].
all: destruct A0 as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcXP.

Module QduZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaGB QVW Qp5 Qc1 QaC7 QmL Qa0s QaDP QFl Qan3 Qbs9 Qas QT QaW Qqq QsY Qvv QpJ QZ Qaq QkO QaE Qef QQ Qa6 Qa9 Qab QhH Qan QJ QN Qa7 Qaz Qbv Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Import QcXP QamY Q6F QZ.
Theorem sload_prelude_band {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v outer region:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site f args ->before_storage_calls f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
G x ->R x ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf x ->
band_state head bs tx msg fence first region outer log buf y.
Proof.
intros builder G R M Links Ev Fr Kb K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx Init Bound EndBuf Live.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold before_storage_calls in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).

exact(storage_warm_band head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a' b' prior kbuf address lo items v outer region ltac:(lia) Mx Fr Ex Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Run Init Bound EndBuf (band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)). }
assert(Foot:globals y=globals x /\
((forall u,w2n u+8<=w2n heap_limit ->memory y u=memory x u) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(binding_heap x ev (strlit "stack_pop") args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A & _ & _ & W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A & W).
split;[exact A|right;now left].
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame c y v(block_key_address bs)C Sx ltac:(pose proof(w2n_lt log);lia) Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En Qvv.charge_lookup)as ->.
destruct(charge_gas_frame c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with (w2n heap_limit) in Start.
intros u H;apply W;intros ->;rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).

destruct Live as(Own & Old).
split.
- refine(buffer_reservations x y kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _ _ Own).
intros u End A H;destruct W as[Heap|[Key|Block]];auto.
- pose proof RM as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
destruct Init as(_ & _ & Bt & Tk).
intros u A;rewrite <-(Old u A).
destruct W as[Heap|[Key|Block]];[apply Heap|apply Key|apply Block].
all: destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QduZ.

Module Qdu0.
Import Qcc QcJ Qar QaFw.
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
Import panLang.
Import Qht QdZ Qbl QaGB QkM QaFy QJb QQg QVW QaO3 Qp5 Qc1 Qa0s Qa8e Qcml QcTC QaFS QbzV QbXK QFl Q1e Qan3 Qa24 QjU Qas QY QT QaW Qap QpJ Qaq QaE Qa4 Qef QQ QcP Qa6 QPs QeT Qtl Qxu Qab Qai QeM QJ Qc9 Qag QaMA Qaa Qqy QN Qa7 QG Qxl Qaz Qbv Qad QdJ Qae.
Import Qapw QiD.
Import Qabi QbMR.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Import QamY Qa7e Qcpf Q6F QZ.
Import QduY QduZ.
Theorem sload_band_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->aligned_stack h ev rec ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf h ->band_state head bs tx msg fence first region outer log buf t /\R t /\bank_words h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time Init LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia) All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y=>band_state head bs tx msg fence first region outer log buf y).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte (Hx & Gx & Rx).
split.
{ refine(band_low head x y bs tx msg fence first region outer log buf Init (proj2 Order) EndBuf Dom Byte _ _ Hx).
- intros;now rewrite(f_equal snd Eq:globals y=globals x).
- intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:operand_heap x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2(proj2 Post))Bank)). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move sload_allowed _ M sload_checked r t
(conj IH (conj Gh Rh)) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit (LiveX & Gx & Rx) En Body Flow.
pose proof(lreach_reached _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
split.
{ refine(band_low head x z bs tx msg fence first region outer log buf Init (proj2 Order) EndBuf Dom Byte _ LowW LiveX).
intros name In;apply Keys;apply in_or_app;now right. }
split.
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Hp & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+ constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx (arithmetic_reader_sound 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Dom Byte (conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl & Words).
destruct(readable_sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Own & Old);split.
+ pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia) Order Gl Dom Byte _ _ Own).
intros u _ I _;exact(Words u I).
+ destruct Init as(_ & _ & Bt & Tk).
intros u A;rewrite <-(Old u A);apply Words.
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply bool_decide_spec in Ch.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(sload_get_band input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v outer region D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia) Init LBuf EndBuf LiveX)as(Keep & Rest).
exact(conj Keep Rest).
+ assert(Allowed:before_storage_calls f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(readable_sload_prelude_call head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
exact(sload_prelude_band head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v outer region M Links Ev Fr Kb K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx Init LBuf EndBuf LiveX).
Qed.
End Qdu0.

Module QcXQ.
Import QaKC Q9s QjK.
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
Import QaRD QRH QkM QQg Qp5 Qzm Qc1 QmL QaAh QaIM QcTD Qcmm QbzV QFl Q1e QaTM QaTK QaSA QaTJ Qas QY QT Qah QMy Qh3 QMB Qazy Qaya Qap QpJ QaT Qaq Qtm QaE Q8l Qef QQ Qtl Qxu QTk Qab Qai Qct Qaf QcB QJ QaY Qc9 Qag Qaa Q09 QN Qa7 QeH QG Qaz Qbv Qad QdJ.
Import Qapw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import QamY Qa7e Qcpf Q6F QZ.
Import Qdu0 Qabi.
Theorem sload_dispatch_band input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->(installed_key_before start pl \/w2n kb+128<=w2n pl) ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->readable_block s bs target ->
witness_cache_after_workspaces start ws ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->cache_locations pl bs msg cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Rows Gs Fetch Run OuterInit LBuf EndBuf IH.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start QcB.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcB.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as <-.
destruct HeadPath as(phead & AtHead).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
pose proof(cache_input_gap pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia) ltac:(lia) Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=band_state head bs tx msg fence first region outer log buf).
assert(KeepBand:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y [F|(_ & Dom & ByteEq & Keys & _)] Words Start.
- exact(band_state_frame head x y bs tx msg fence first region outer log buf F Start).
- exact(band_low head x y bs tx msg fence first region outer log buf OuterInit (proj2 Order) EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(placed_rows_dispatch Q KeepBand main sys s t ev rec 84 bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run))).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sload)h)in Body.
change(evaluate(function_body guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:sload_get_entry start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After O BA LowFloor (fun q u L=>Sk q u(lreach_reached _ _ _ _ L))
Gh Rh Ch Visit Here)as(_ & _ & Cx & _).
split;[exact(Sk _ _ (lreach_reached _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(cache_prefix_reads _ ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq x (set_locals ls(dec_clock x)) ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(cache_at_sload_from_get input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(sload_writers_from_cache start _ rec lower M Base
(reached_trans _ _ _ _ _ _ Sys Body) U P Cache)as Writers.
pose proof(world_sites_from_writers start _ rec lower M Base (reached_trans _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time (reached_return_time _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>world_read_writers input ctxt s0 k x (w2n rec) D
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Body)At)
(executing_stack_floor s ev rec(proj1 Live))(world_state_reads_from_trie input ctxt s0 k sys x z sp lower v bs (w2n rec)
D M Base Sys (reached_trans _ _ _ _ _ _ Body At) U P Bs0 ltac:(lia) Ptr T End
(executing_stack_floor s ev rec(proj1 Live)) Bound (Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(initialized_read_frames input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia) Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
destruct(sload_band_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r outer region D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End OuterInit LBuf EndBuf (band_state_frame head s h bs tx msg fence first region outer log buf Eq IH))
as(Reserve & Ry & Bank).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
exact Reserve.
Qed.
End QcXQ.

Module QcXR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkH BBCopy Qapw QQg QzI Q3p QaoT Qavx Qagn Qbe2 Qbqf QMv QbAb QccF QbnH Qb4f QrK QaXL QLQ Qas QT Qav QMy Qap QdR QaT QZ QaK Qak QaE Qp9 QQ QkC QbO Qai QJ QN QG Qaz Qgo QdJ.
Import Q7v QWX Qabi QcAN QbMS.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Import BBCopy QbiS QlA Qbqd Qcx QFM Q1J QKV Qabj QbiX QaoS QaB0 QhY QbbB QTN Q7v QqJ QQg QasX QzI Qamj Qbs2 Qa5P Qbk9 QWX QbnM Qbtd QaXR Qbla QbgL Qbe5 Qavx QbgM Qbk8 Qagn QbiV QbnL QbkX Qbql QrK Q1g QaJ7 Qbqs Qgu Qas QY QT Qav QMy QfD QhB QiD Qiy Qap QdR QaT QZ Qbf QcY QaK Qak Qtm QaE Qp9 Qlo QqL QQ QbO Qpg Qab Qai QJ Qac Qaa QN QG Qaz Qgo.
Import QmL QcXQ QamY Q6F QbAL Qp5 QaO.
Theorem sload_body_band input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->w2n(block_key_address bs)+64<=w2n log ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib HeadPath KeyGap G O BA Low After Key Kpl PL Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qav.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct Layout as(ws & cache & items & Work & _ & _ & Loc & Prefix & Sep & Rows).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Saved ev Ev))
as(cm & target & Ptr & Cell & Slot & Account).
exact(sload_dispatch_band input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak ws kb cache items cm target tab region D M Base Root Site Time U P Sponge Nib HeadPath (or_intror Kpl) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl Slot) Ptr Cell Account Work Prefix Sep Loc Rows G Fetch Call).
Qed.
Import ListNotations.
Theorem band_without_sload input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab cell dir floor packet stop:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
metered_head x ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_pending [84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Nib HeadPath G O BA Low Key Kpl PL Read Before After Layout Sep Bank Live Fuel Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=84))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(sload_body_band input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Nib HeadPath KeyGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq G) O BA Low After Key Kpl PL
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read) Seed LogBuf EndBuf Ia).
Qed.
End QcXR.

Module QcXS.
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
Import QY QT Qah QU QMg Qee QfD Qcm QaT QZ QbM Qaq QaK Qa4 QQ QbO QaN Qct QJ Qac QmC QN QEg QanQ QaF Qjt.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.


Import Qlp QamY Q6F Qa7e Qaz.
Lemma simple2_band_dispatch {F} (op:N) (Kind:List.In op simple2_ops) main(start a out:state 64 F)ev rec head bs tx msg fence first region tab log buf:
startup_stack a ev rec ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
scratchStart<=w2n rec ->outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
let I:=band_state head bs tx msg fence first region tab log buf in
let Q:=fun y:state 64 F=>I y /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in
(forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->
I y) ->
evaluate(frame_dispatch_call,a)=(None,out) ->I out.
Proof.
intros Live Site Fetch M Fe Gap Low Seed Order EndBuf I Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[exact(band_state_frame head x y bs tx msg fence first region tab log buf SF W)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals a)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code a);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(band_state_frame head z (set_locals (locals a) z) bs tx msg fence first region tab log buf eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.

destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(band_state_frame head u out bs tx msg fence first region tab log buf End _).
exact(band_low head entry u bs tx msg fence first region tab log buf Seed Order EndBuf Dom Byte Keys (fun addr H0=>Words addr ltac:(lia)) (band_state_frame head z entry bs tx msg fence first region tab log buf eq_refl Qz)).
Qed.
End QcXS.

Module Qdu1.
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
Import QRH QkM Qa5H QOU Qp5 Qabi Qa8n Qa8m QmL QFl Q1e Qco9 QbIv QcDl Qas QT QU Qap QpJ QaE QjK QQ Qa6 Qab Qai QSt QfH QJ Qc9 Qac Qaa QN Qar QG Qaz QaOg Qbv QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation original:=(function_body guestFn_get_storage_original).
Import QcXN QcXO QcDw QamY Q6F.
Theorem original_band input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf c ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys At U P Sponge NOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Init Bound EndBuf Live.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(band_state_frame head c t bs tx msg fence first region outer log buf Frame Live).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(storage_block_band head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value outer region
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write Init Gap Bound
(band_state_frame head c mark bs tx msg fence first region outer log buf Entry Live))as Updated.
refine(band_state_frame head done_ t bs tx msg fence first region outer log buf Exit _).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Cut:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Cut.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
change(clock t<=clock done_)in Cut.
assert(Timed:lower<=clock done_)by lia.
refine(storage_witness_band input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v outer region D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (NOrder nib Nib) _ Read Timed Init Gap EndBuf (band_state_frame head marked before bs tx msg fence first region outer log buf Next Updated)).
+ destruct Order;lia.
+ apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact Timed.
Qed.
End Qdu1.

Module Qdu2.
Import QaKC.
Import Qcc QcJ Qar QaFw.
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
Import QRH QkM QcDm QhU Qapw QcXu Qvb QOU Qp5 Qabi Qbta Qa9T QbAh QmL Q9s QayE QaNr QaSD Qcb5 QFl Q1e QjU Qas QY QT QU Qap QpJ Qaq QaE Qef QQ Qa6 Qab Qai Qan QJ Qc9 Qac Qaa QaQ QN Qar Qa7 QG Qaz Qbv Qad QdJ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import QamY Qa7e Qcpf Q6F QZ.
Import Qdu1.
Theorem store_original_band input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf x ->(G t /\R t) /\band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(readable_sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(readable_beacon_get_storage_original input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep HeadNib InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- exact(original_band input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb outer region D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time Init LBuf EndBuf (band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)).
Qed.
Theorem store_current_band input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
readable_block x bs target ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
outer_seed head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf x ->
(G t /\R t) /\band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(readable_sstore_prelude head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b original_phrase read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(sstore_address_entry u target read_args op ol ort (lreach_code _ _ _ _ (proj1 M)Visit) Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0 & _ & _ & _ & _ & _ & Lim0 & BT0 & TF0 & FM0 & MF0 & FH0 & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
destruct(readable_beacon_get_storage_original input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr (All _ _ Visit) Order PL Gap After O BA Low
(readable_block_frame u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep OriginHead InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Gz & Rz).
pose proof(cache_placed_slab h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pe.
destruct(readable_original_placed input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(readable_block_frame u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep K88 ltac:(lia) PW Pe Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & First).
pose proof(readable_block_frame x z bs target (eq_sym Close) Position)as Kz.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
split.
{ exact(readable_beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ OriginHead (cache_input_gap pl bs msg next ltac:(lia) ltac:(lia) LocZ)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time). }
{
exact(get_storage_band input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb outer region D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time Init LBuf EndBuf (band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)). }
Qed.
End Qdu2.

Module Qdu3.
Import QaKC.
Import Qcc QcJ.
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
Import QkM QaFy Qjw QhU Qapw QbIB QatU QOU Qp5 QaDe Qbe8 QavW Qabi Qbtb Qa9T Qc1 QmL Qa4q QbR3 Qa8e Q9s QayE QaOk QaDS QaO6 QFl Q1e QcDk Qcop QcXv QcB6 Qas QY QT Qqq Qcm QsY Qap QpJ Qaq QkO Qq1 QaE Qa4 QH6 Qef QQ Qa6 Qab Qai Qan QJ Qc9 Qaa QaQ QN Qam Qar Qa7 QG Qaz Qbv QdJ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Import QcXP Qdu2 QamY Q6F Qaq1 QZ.
Theorem store_body_band sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
(created_key h bs tx msg fence first target \/separated_block_account_key bs target) ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->

runtime_tables_owning h bs tx msg fence first sel ->apart_from sel cache ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf h ->
G h ->R h items ->
let Live:=fun u=>G u /\pinned_reads origin u bs tx msg /\band_frame head u bs tab log buf /\pending_reservations h u bs pl rows n bo arr tx log builder msg fence first in
pinned_reads origin h bs tx msg ->
(forall site args x p ls rt v z,lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Init LBuf EndBuf (Start & Old) Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
pose proof Own as(top0 & _ & _ & _ & _ & _ & Hi0 & _ & TF0 & FM0 & MF0 & FH0 & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Range:forall ptr,protected_band bs tab log buf ptr ->
w2n bs<=w2n ptr /\w2n ptr+8<=w2n tx /\
(w2n ptr+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n ptr)).
{ intros ptr A0;destruct Init as(_ & _ & Bt & Tk).
destruct A0 as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt top0);lia);lia. }
change(w2n top0<=scratchStart)in Hi0.
assert(Done:Live t).
2:{ destruct Done as(Gt & _ & Bt & Pt);exact(conj(Pt (RM t Gt) _ Start) Bt). }
refine(sstore_flow h t ev Live r lower M Ev Fr _ _ (conj Gh(conj Ih(conj Old(fun _ _ RX=>RX)))) Run Good Time).
- intros x y Mx Op (Gx & Ix & Mem & Pre).
pose proof(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
assert(My:band_frame head y bs tab log buf).
{ intros loc A0;destruct(Range loc A0)as(Lx & Hx & Side).
rewrite(proj2(proj2(proj2 Op)) loc ltac:(lia));exact(Mem loc A0). }
refine(conj Gy(conj _ (conj My (pending_operand h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia) Order Op Pre)))).
destruct Op as(_ & Dm & B & W).
pose proof(RM x Gx)as(hp & _ & _ & _ & H & _ & Lim & _).
refine(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first (RM x Gx)(RM y Gy)
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp (RM x Gx)(RM y Gy) H Dm B _)) Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here (Gx & Ix & Mem & Pre) En Body Bound.
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx (conj Gl(conj Dom(conj Byte _))) Gx).
intros ptr H;change scratchStart with (w2n heap_limit)in H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- exact(evm_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia) Before ltac:(lia) O BA Low Gl Dom Byte W).
- exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL (proj1 Order) Gap ltac:(lia) O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(pinned_peers origin x z bs pl rows n bo arr tx log builder msg fence first (RM x Gx)(RM z Gz) _ Dom Ix).
pose proof(RM x Gx)as(top & _ & _ & _ & H & _ & Cap & _).
destruct Eff as[S|[W|W]].
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z top (RM x Gx)(RM z Gz) H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z top (RM x Gx)(RM z Gz) H Dom Byte _)).
intros;apply W;right;lia.
- exact(read_peers_key x z bs pl rows n bo arr tx log builder msg fence first (proj1 Order)(proj2 Order) Gl Dom Byte W (RM x Gx)). }
split.
{ intros loc A0;destruct(Range loc A0)as(Lx & Hx & Side);rewrite <-(Mem loc A0);destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(stack_cells_high ev loc Fr Bad)as LL;change(scratchStart<=w2n loc)in LL;lia.
- apply W;right;lia.
- apply W;lia. }
refine(pending_buffer h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia) Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(saved_warm_entry head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_ & Rx).
destruct(proj2(readable_sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(runtime_warm_reads origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML Order (RM e Ge)
(proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix) Body). }
pose proof(storage_warm_packet sel head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low Ge
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body)as Wp.
pose proof(storage_warm_band head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v tab region ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low Ge
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body Init LBuf EndBuf (band_state_frame head x e bs tx msg fence first region tab log buf eq_refl (conj (Pre (RM x Gx) _ Start) Mem)))as BandWarm.
assert(Next:packet_reservations x z bs tx msg fence first sel)
by exact(packet_reservations_trans x e z bs tx msg fence first sel (packet_reservations_frame x e bs tx msg fence first sel eq_refl) Wp).
split.
{ exact(proj2 BandWarm). }
intros _ X RX;exact(proj1(Next X (Pre (RM x Gx) X RX))).
+ destruct(readable_saved_original_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx & Step).
destruct(store_original_band input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v tab region D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound Init LBuf EndBuf (conj (Pre (RM x Gx) _ Start) Mem))as(_ & NextBand).
destruct(store_original_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz & _) & Keep). refine(conj Gz(conj (Keep Ix) (conj _ _))).
* exact(proj2 NextBand).
* intros _;exact(preserve_reservations_trans h x z bs tx msg fence first (Pre Rx) Step).
+ pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:readable_block x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(created_key_reads x bs tx msg fence first target (created_key_keep h x bs tx msg fence first target (Pre (RM x Gx)) Created) Index))
as(hq & item & Pq & Sq & Rq & Wq & Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(located_readable_key x bs pl rows n bo arr tx log builder msg fence first target (RM x Gx) Index Pos). }
destruct(store_current_packet sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Own Away)as(_ & Next).
destruct(store_current_band input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v tab region D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Init LBuf EndBuf (conj (Pre (RM x Gx) _ Start) Mem))as(_ & NextBand).
destruct(store_current_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz & _) & Iz).
refine(conj Gz(conj Iz (conj _ _))).
* exact(proj2 NextBand).
* intros _ X RX;exact(proj1(Next X (Pre (RM x Gx) X RX))).
+ exact(Write site args x p ls rt v z At Here (conj Gx(conj Ix(conj Mem Pre))) En Body Bound).
Qed.
End Qdu3.

Module QcDx.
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
Import Qaw QOU Qc1 QRz QT QU Qap Qak QGZ QQ QcP Qtl Qp3 QNF Qab Qai QJ Qhq Qpa Qaa QFH QaH QaQ QFw QN Qam QG QsN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QbAK Qbtv QaUS QaE2 QamY Q6F Qaq1 Qaz QfO QZ.
Theorem optional_band input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first head region outer buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,((account_key_phase true s tx key /\account_block_key s bs key) \/
(table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key)) ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start Visit U P Run Time Sponge key Kind Ka RM Init Gap L B0 (RX & Old).
set(X:=band_owns region bs buf)in *.
pose proof(band_outer head s bs outer log buf Init Old)as Seed.
assert(G:w2n(block_key_address bs)+64<=w2n tx)by lia.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qak.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
assert(W0: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\outer_seed u bs outer)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
exact(seed_words en last bs outer tx msg fence first hp O Ro H G Keep Fz). }
assert(Result:runtime_tables_owning t bs tx msg fence first O /\outer_seed t bs outer /\frozen O bs s t).
{ destruct Kind as[(Kp & Kb)|(Kp & Kb)].
- destruct(tri_optional_account_tables (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)as(_ & Own & Keep).
exact(conj Own(conj (proj2(proj2(seed_optional_account _ s s t outer key ret bs pl rows n bo arr tx log builder msg fence first O Ms (reached_root _ _) RM Tables Seed BsR TxR MsgR Kp Kb Ka W0 Run))) Keep)).
- refine(proj2(resident_outer outer bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR s
_ s s t key ret Ms (reached_root _ _) RM Kp Kb Ka Run _ (conj Tables(conj Seed(fun a _=>eq_refl))))).
intros x y v Hit R Read (T & A & Y).
destruct(W0 x y v Hit (conj R(conj T A)) Read)as(Ry & Ty & Ay).
exact(conj Ry(conj Ty(conj Ay(proj2(proj2(W x y v Hit (conj R(conj T Y)) Read)))))). }
destruct Result as(Own & (_ & Final & _) & Fz).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I) Own)|].
refine(band_frame_trans head s t bs outer log buf Old _).
pose proof Seed as(Name & Root & Bt & Tk).
intros a [Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(block_key_address bs),(receipt_region_size (block_key_address bs)(band_end buf)).
split;[right;right;auto|unfold contained_word,receipt_region_size;rewrite band_end_exact by lia;lia].
- apply Fz;split;[rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End QcDx.

Module Qdu4.

Import Qcc QcJ.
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
Import Qjw QbwH QbMC QatU Qa4v QOU Qp5 Qc1 QmL QaH1 QFl QaMF Qas QT QU Qap QpJ QaE QQ QcP Qtl Qp3 QTk Qab Qai QJ QhL Qac Qaa QN QG QxA QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Import QamY QcDx Q6F Qaz.
Theorem sstore_band_selection input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx target ->account_block_key s bs target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\band_state head bs tx msg fence first region tab log buf en /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time Init Gap LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map (Qaa.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
destruct(beacon_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qaa.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:band_state head bs tx msg fence first region tab log buf after).
{
exact(optional_band input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head region tab buf
D (Qaa.reached_trans _ _ _ _ _ _ (Qaa.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target (or_introl(conj (account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block))) Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables)) Init Gap LBuf EndBuf (band_state_frame head s account bs tx msg fence first region tab log buf Entry IH)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(sstore_selection head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me (MoveG after en Frame Ga) (MoveR after en Frame Ra) B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(band_state_frame head after x bs tx msg fence first region tab log buf E Save)|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem created_band_selection input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
created_key s bs tx msg fence first target ->read_indexes s bs tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\band_state head bs tx msg fence first region tab log buf en /\preserves_reservations s en bs tx msg fence first /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time Init Gap LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map (Qaa.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
pose proof(preserve_reservations_frame s account bs tx msg fence first Entry)as Pre.
destruct(created_key_reads account bs tx msg fence first target
(created_key_keep s account bs tx msg fence first target Pre Created)
(read_indexes_state_frame s account bs tx Entry Ix))as(Phase & Block).
destruct(resident_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qaa.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:band_state head bs tx msg fence first region tab log buf after).
{
exact(optional_band input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head region tab buf
D (Qaa.reached_trans _ _ _ _ _ _ (Qaa.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target (or_intror(conj Phase Block)) Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables)) Init Gap LBuf EndBuf (band_state_frame head s account bs tx msg fence first region tab log buf Entry IH)). }
assert(Saved:packet_reservations s after bs tx msg fence first (fun _ _=>False)).
{ apply(packet_reservations_trans s account after bs tx msg fence first (fun _ _=>False) (packet_reservations_frame s account bs tx msg fence first (fun _ _=>False) Entry)).
exact(resident_packet (fun _ _=>False) input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ (Qaa.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target Phase
Block Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(sstore_selection head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me (MoveG after en Frame Ga) (MoveR after en Frame Ra) B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(band_state_frame head after x bs tx msg fence first region tab log buf E Save)|].
split;[exact(preserve_reservations_trans s after x bs tx msg fence first (fun X R0=>proj1(Saved X R0)) (preserve_reservations_frame after x bs tx msg fence first E))|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End Qdu4.

Module Qdu5.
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
Import Qaw QbgE Qa5R QbD7 Qa26 Qa4k QaH1 QU QDu QFq QpJ QaE QaQH QQ QbL QaH QaQ QN Qam Qar QxA Qad.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Import Qqy QHG Q6F Qaq1 Qaz QZ.
Import ListNotations.

 
Theorem selected_band {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count target ret tab buf:
mapped s ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
outer_seed s bs tab ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=lo ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
band_frame s t bs tab log buf.
Proof.
intros M (Count & _ & Id & Live & Targets & Ptr & Keys & Inner & Floor & Cover & Choice)
(_ & _ & Bt & Tk) Low Gap After EndBuf Lower Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
assert(OH:w2n(table_address outer)<=w2n hp).
{ pose proof(ready_segments_below s hp outer (table_address outer) 88 (proj1 Ro) (or_introl(conj eq_refl eq_refl)));lia. }
set(post:=(n2w(w2n log+journal_bytes):word 64)).
assert(Post:w2n post=w2n log+journal_bytes)by(unfold post;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
set(X:=fun (b:word 64) len=>(b=log /\len=journal_bytes) \/(b=bs /\len=w2n log-w2n bs) \/ (b=post /\len=w2n buf-w2n post)).
assert(Size:24<=journal_bytes)by(vm_compute;discriminate).
assert(Bounds:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [[-> ->]|[[-> ->]|[-> ->]]];lia. }
assert(Group:forall r,reusable_instance_ready s hp r ->w2n tx<=w2n(table_address r) ->reusable_instance_group s hp X [r]).
{ intros r R Above;split.
- intros q [<-|[]];split;[exact R|].
intros b len c n Own Seg;pose proof(reusable_segment_above_address s hp r c n R Seg).
unfold segment_apart;destruct Own as[[-> ->]|[[-> ->]|[-> ->]]];lia.
- intros q u [<-|[]] [<-|[]] Ne;contradiction. }
assert(Keep:forall b len a,X b len ->segment_apart b len log journal_bytes ->contained_word b len a ->memory t a=memory s a).
{ destruct Choice as[Miss|(r & I & W & Pair)].
- assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
destruct(mixed_miss_group s t hp log outer target kb ret X []
M H Base Al Fit J Cap Ro Q Table Addr (Group outer (proj1 Ro) ltac:(lia)) ltac:(intros q []) Bounds (or_introl(conj eq_refl eq_refl)) K Miss Run)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Save & _);exact Save.
- destruct(Each r I)as(Tr & Earlier & _).
pose proof(Floor (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as Hi.
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret X [] M H Fit J Cap Tr Q Pair K
(Group r (proj1 Tr) ltac:(lia)) ltac:(intros q []) Bounds (or_introl(conj eq_refl eq_refl)) Run)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Save & _);exact Save. }
intros a [Inside|[-> | -> ]].
- apply(Keep post (w2n buf-w2n post));[right;right;auto|unfold segment_apart;lia|unfold contained_word;lia].
- apply(Keep bs (w2n log-w2n bs));[right;left;auto|unfold segment_apart;lia|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- apply(Keep bs (w2n log-w2n bs));[right;left;auto|unfold segment_apart;lia|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qdu5.

Module Qdu6.

Import Qcc QcJ.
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
Import Qjw QccO QcXs Qp5 QbYn QbIo Qas QT QU Qap QpJ Qq1 QaE QQ Qtl Qp3 Qai QJ QhL QaQ QN Qam Qar QG QaJ QaS QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qdu4 Qdu5 QamY QaE2 Q6F Qaq1 Qaz.
Theorem set_storage_located_band input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->separated_block_account_key bs target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->

w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf y ->band_frame head z bs tab log buf.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Live.
assert(Keys:account_key_phase true y tx target /\account_block_key y bs target).
{ destruct Position as[Early|Hi].
- exact(located_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(sstore_band_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr Arg Body Bound Init Gap ltac:(lia) EndBuf Live)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(located_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
pose proof Save as(RX & Words).
pose proof RX as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
assert(Lo:88<=w2n bs)by(change(2701132496<=w2n pl)in Sponge;lia).
refine(band_frame_trans head en z bs tab log buf Words _).
intros a0 W;rewrite(f_equal (@memory _ _) Frame:memory z=memory fin).
exact(selected_band en fin bs tx prior log kb address lo L hp outer registry count target v tab buf Me Selected
(band_outer head en bs tab log buf Init Words) Lo Gap Room EndBuf ltac:(lia) Older A K T (fun _=>Query) Update a0 W).
Qed.

Theorem created_storage_band input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->created_key y bs tx msg fence first target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->

w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf y ->band_frame head z bs tab log buf.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Live.
destruct(created_band_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Position Iy Addr Arg Body Bound Init Gap ltac:(lia) EndBuf Live)
as(en & fin & hp & outer & registry & count & _ & Save & Keep & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(created_key_row en bs tx msg fence first target (Build_record_table 32 20 24 8) hp outer
(created_key_keep y en bs tx msg fence first target Keep Position) ltac:(cbn[tx_rows List.In];tauto) eq_refl
(proj2 Slot) Ptr (proj1 Ro))as Query.
pose proof Save as(RX & Words).
pose proof RX as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
assert(Lo:88<=w2n bs)by(change(2701132496<=w2n pl)in Sponge;lia).
refine(band_frame_trans head en z bs tab log buf Words _).
intros a0 W;rewrite(f_equal (@memory _ _) Frame:memory z=memory fin).
exact(selected_band en fin bs tx prior log kb address lo L hp outer registry count target v tab buf Me Selected
(band_outer head en bs tab log buf Init Words) Lo Gap Room EndBuf ltac:(lia) Older A K T (fun _=>(or_intror(or_introl(or_intror Query)))) Update a0 W).
Qed.
End Qdu6.

Module Qdu7.
Import Qcc QcJ.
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
Import QkM Qjw QcB7 QbwH QbwI QhU QcB5 Qapw QbIB QatU Qp5 QavW Qabi Qc1 QmL QcnG QcXt Q9s QaUN QaJ4 QFl Q1e QcXw QLQ QjU Qas QY QT Qap QpJ Qaq Qq1 QaE Qa4 Qef QQ Qa6 Qab Qai QJ Qc9 QhL Qaa QaH QaQ QN Qam Qar Qa7 QG Qaz Qbv QdJ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Import Qdu3 Qdu6 QamY Q6F Qaq1.
Theorem sstore_body_band sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
(created_key h bs tx msg fence first target \/separated_block_account_key bs target) ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
remaining_links h tx ->
runtime_tables_owning h bs tx msg fence first sel ->apart_from sel cache ->
lo<=w2n stop ->
outer_seed head bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf h ->
G h ->R h items ->
pinned_reads origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Own Away Packet Init Room EndBuf Initial Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(store_body_band sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r tab region D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Init ltac:(lia) EndBuf Initial Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here (Gx & Pins & Mem & Pre) En Body Bound.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(created_write_records input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_ & Rows & _) & _);exact Rows.
- destruct(located_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_ & Rows & _);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(storage_buffer_rows y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia) Ry)as Wy.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(read_indexes_state_frame x y bs tx eq_refl Ix)as Iy.
assert(Result:G z /\pinned_reads origin z bs tx msg /\
(runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first ->preserves_reservations y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(created_top_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Iy (created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (RM x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position) Addr KeyArg Older Body Bound)as Post.
destruct(created_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy
(created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (RM x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position)
(pinned_frame origin x y bs tx msg eq_refl Pins) Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz Post)).
- destruct(located_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
(pinned_frame origin x y bs tx msg eq_refl Pins) Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz(set_storage_top_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz & Iz & Post).
refine(conj Gz(conj Iz (conj _ _))).
{ pose proof(band_state_frame head x y bs tx msg fence first region tab log buf eq_refl (conj (Pre (RM x Gx) _ (proj1 Initial)) Mem))as Y.
destruct Position as[Position|Pos].
- exact(created_storage_band input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v tab region
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy
(created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (RM x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position)
Addr KeyArg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Y).
- exact(set_storage_located_band input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v tab region
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
Addr KeyArg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Y). }
intro Rt;refine(preserve_reservations_trans h x z bs tx msg fence first (Pre (RM x Gx)) _).
exact(preserve_reservations_trans x y z bs tx msg fence first (preserve_reservations_frame x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End Qdu7.

Module Qdu8.
Import QjK.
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
Import QRH QkM QFM Qjw QaLi QhU QQg Qvb Qp5 QavW QasU Qabi QiY Qc1 QmL Q9s QFl Q1e QcXx QLQ Qas QY QT Qah QMy Qh3 QMB Qazy Qaya Qap QpJ QaT QZ Qaq Qtm Qq1 QaE Qi5 Q8l Qef QQ Qab Qai Qaf QcB QJ QaY Qc9 Qag Qaa Q09 QaQ QN Qam Qar Qa7 QG Qaz Qbv QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Import Qim QcXS QamY Qdu7 Q6F Qc1.
Theorem sstore_dispatch_band ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first s ev ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n tx+72<=w2n address ->remaining_links s tx ->w2n msg+176<=lo ->beacon_reads s bs tx msg ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->
cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
lo<=w2n stop ->
outer_seed head bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib HeadPath Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Work PW Placed Location Prefix Sep Rows Packet Seed Room EndBuf Initial Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start QcB.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcB.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as <-.
pose proof Loc as(pm0 & addr0 & P0 & C0 & K0 & L0).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))
as(cm & target & Ptr & Cell & Safe & Account).
destruct HeadPath as(phead & AtHead).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
pose proof(executing_stack_floor s ev rec(proj1 Live))as Lrec.
set(sel:=fun (_:word 64) (_:N)=>False).
assert(Own:runtime_tables_owning s bs tx msg fence first sel).
{ exact(runtime_subset s bs tx msg fence first sel _ (proj1 Initial) (fun _ _ H0=>False_rect _ H0)). }
refine(simple2_band_dispatch 85 (or_introl eq_refl) main sys s t ev rec head bs tx msg fence first region tab log buf (proj1(proj1 Live)) Path Fetch Ms Fr Gap Lrec Seed (proj2 Order) EndBuf _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
assert(Hm:remaining_links h tx)by(exact(proj2(call_records_frame s h tx msg Eq)Marks)).
assert(Mode:created_key h bs tx msg fence first target \/Qq1.separated_block_account_key bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(created_key_keep s h bs tx msg fence first target (preserve_reservations_frame s h bs tx msg fence first Eq) Created). }
exact(sstore_body_band sel s input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r tab region D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL GapK After O BA LowF
(fun p u A=>Sk p u(lreach_reached _ _ _ _ A)) Safe Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep Mode PW (cache_placed_eq s h ws bs Eq Placed) Location Hm
(preserve_reservations_frame s h bs tx msg fence first Eq sel Own) ltac:(intros ? ? ? ? H0;contradiction) Packet Seed Room EndBuf (band_state_frame head s h bs tx msg fence first region tab log buf Eq Initial)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)
(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia) After Eq Rows)
(pinned_frame s s h bs tx msg Eq (conj Reads(fun _ _=>eq_refl))) Older Above Eval Good End).
Qed.
End Qdu8.

Module QcXT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkH BBCopy Qapw QQg QzI Q3p QaoT Qavx Qagn Qbe2 Qbqf QMv QbAb QccF QbnH Qb4f QrK QaXL QLQ Qas QT Qav QMy Qap QdR QaT QZ QaK Qak QaE Qp9 QQ QkC QbO Qai QJ QN QG Qaz Qgo QdJ.
Import Q7v QWX Qabi QcAN QbMS.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Import BBCopy QbiS QlA Qbqd Qcx QFM Q1J QKV Qabj QbiX QaoS QaB0 QhY QbbB QTN Q7v QqJ QQg QasX QzI Qamj Qbs2 Qa5P Qbk9 QWX QbnM Qbtd QaXR Qbla QbgL Qbe5 Qavx QbgM Qbk8 Qagn QbiV QbnL QbkX Qbql QrK Q1g QaJ7 Qbqs Qgu Qas QY QT Qav QMy QfD QhB QiD Qiy Qap QdR QaT QZ Qbf QcY QaK Qak Qtm QaE Qp9 Qlo QqL QQ QbO Qpg Qab Qai QJ Qac Qaa QN QG Qaz Qgo.
Import QmL QcXQ QamY Q6F QbAL Qp5 QaO.
Import Qdu8 Q9t.
Theorem sstore_body_band_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->w2n(block_key_address bs)+64<=w2n log ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->outer_seed head bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib HeadPath KeyGap G O BA Low Older Above Len After Key Kpl PL Layout
(((B & Xs) & Chain) & _)
Joint Fetch Call Saved.
pose proof(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint)as ReadFacts.
destruct Joint as(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf).
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qav.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
intros Seed Room EndBuf Initial.
exact(sstore_dispatch_band ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb tab region
D M Base Root Site Time U P Sponge Nib HeadPath Kpl PL Fr Gap Align L (proj1 Ix) (proj1 Saved ev Ev) G KeyGap After O BA Low Older
(proj1(proj2 Saved)) Above ReadFacts Key Work PW Placed Location Prefix Sep Rows Len Seed Room EndBuf Initial Fetch Call).
Qed.
Import ListNotations.
Theorem band_without_sstore input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab cell dir floor packet stop:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
metered_head x ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_pending [85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Nib HeadPath G O BA Low Older Above Len Key Kpl PL Read Before After Layout Sep Bank Live Fuel Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=85))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(sstore_body_band_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Nib HeadPath KeyGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq G) O BA Low Older Above Len After Key Kpl PL
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read) Seed LogBuf EndBuf Ia).
Qed.
End QcXT.

Module Qdu9.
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
Import Qpu Qabj QaG5 Qago Qas QY QT QU QdR QZ QaE QQ QcQ Qab Qbz Qan QJ QbL QzQ QN Qam Qar Qa7 QbMY Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Import QbE QJI Qaz Qcei QaH Qaw QZ QamY QaUS Q6F QbIh Qim Qa9N QkC QQQ QaQ.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>destruct_layout_step o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma destruct_warm_protected head region tab (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n bs ->message_warm_order x msg ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros M B At Here En Run Low (Ord & _) (_ & _ & Bt & Tk) Gap EndBuf (Own & Old).
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
assert(Key:has_word y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _).

set(X:=band_owns region bs buf).
set(O:=fun ptr size=>X ptr size \/message_table_regions bs pl rows n bo arr tx log builder fence first ptr size).
assert(RO:runtime_tables_owning y bs tx msg fence first O).
{ exact(combine_runtime_regions y bs tx msg fence first X _ (owning_state_frame x y bs tx msg fence first X eq_refl Own) RM). }
split.
- refine(runtime_subset z bs tx msg fence first X O _ (fun ptr size I=>or_introl I)).
refine(warm_address_regions y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit) _ _ _ RO).
+ right;left;left;left;split;reflexivity.
+ right;left;right;split;reflexivity.
+ right;right;split;reflexivity.
- assert(Above:w2n tx<=w2n(table_address a)).
{ rewrite TA,(proj1 Links);change(w2n msg+176<=w2n(load_table(memory y)msg 152))in Ord;lia. }
pose proof(warm_event_older y z hp a _ bs tx Mx Hp Lim Row Low ltac:(lia) ltac:(lia) Above
(warm_address_event y z ev a _ v Fr Mx Act S168 Key Run))as Keep.
intros ptr W;rewrite Keep;[exact(Old ptr W)| |].
all: destruct W as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Warm.
End Qdu9.

Module Qdva.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH Qpu Qa9I Qjw Qa3d Qaus QaWx Qa66 QhY QRO QiY Qc1 QbAl QbIA QrK QjU Qas QT QU Qap Qak QaE Qi5 QQ Qa6 Qab Qai Qan QJ Qac Qaa QN Qa7 QG.
Import Qabj.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import QbAK Qbtv QaE2 QamY Q6F Qaq1 Qaz QaH Qg2.
Theorem destruct_getter_protected input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached QG.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B Eq Loc Order At Here En Run Bound Old.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(readable_getter_inputs input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D (reached_trans _ _ _ _ _ _ Sys Hit) U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:has_word y(strlit "addr")key)by reflexivity.

pose proof(runtime_msg_state_frame x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)as RM.
destruct(band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old)as(Own & Pre).
pose proof(band_outer head y bs tab log buf Seed Pre)as Sy.
destruct Key as[Sep|New].
- assert(Mode:lookup_key y bs tx key).
{ destruct Sep as[Low|Hi];[exact(paid_low_key y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
destruct(key_facts_of_lookup y bs tx key (proj2(proj2 I)) Mode)as(Kp & Kb).
destruct(account_band input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run Bound RM Sponge key Kp Kb A Own Sy Gap LBuf EndBuf)as(Rz & Post).
exact(conj Rz(band_frame_trans head y z bs tab log buf Pre Post)).
- destruct(created_key_reads y bs tx msg fence first key
(created_key_keep x y _ _ _ _ _ _ (preserve_reservations_frame x y _ _ _ _ _ eq_refl) New)(proj2(proj2 I)))as(Tx & Bl).
destruct(resident_account_band input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run Bound RM Sponge key Tx Bl A Own Sy Gap LBuf EndBuf)as(Rz & Post).
exact(conj Rz(band_frame_trans head y z bs tab log buf Pre Post)).
Qed.
End Qdva.

Module QcXU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH Qbl Qpu Qa3d Qaus QaG5 QhY Qcns Qa9M QrK QjU Qas QT QU Qap QZ Qak QaE Qi5 QQ QcQ Qab Qai Qan QJ QaY Qaa QN Qa7 QG Qae.
Import Qabj.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import Qg2 QcDx QamY QbIX Q6F Qaz Qfy QaH.
Theorem alive_protected input ctxt s0 k sys (en z:S) ret lower bs pl rows n bo arr tx log buf msg fence first target head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_return_time _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
assert(Mid:C y).
{ exact(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge target (or_introl(conj Kp Kb)) eq_refl
(runtime_msg_state_frame en x bs pl rows n bo arr tx log builder msg fence first eq_refl Layout) Seed Gap LBuf EndBuf
(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Live)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(band_operand head y _ bs tx msg fence first region tab log buf Seed ltac:(lia) EndBuf _ Mid).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem destruct_alive_protected input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached QG.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
QJ.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B At Here En Run Old.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(alive_protected input ctxt s0 k sys y z v lower bs pl rows n bo arr tx log buf msg fence first (ev+n2w 240)%w head region tab
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Seed Gap LBuf EndBuf (runtime_msg_state_frame x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) (band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old) Run).
Qed.
End QcXU.

Module Qdvb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbl QaDR QkM QVW QaDQ QY QT QaKE Qani QU Qax QcS QpJ QbcQ QaE QQ Qa6 QcO QeT QeM Qaf Qan QaqN QJ QbeQ Qag QN Qha Qaz QaTL Qbv Qao Qwx.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](QcO.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.


Import Qab QkB Qqy QZ QaJ Qhw QMq QaH Qbe QbL Qar QaS Q6F Qaq1 QHG QsM Qam Qaw Qad.
Theorem clear_prefix_band {F}(en caller:state 64 F)
bs pl rows n bo arr tx log builder msg fence first root buf:
mapped en ->indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed en bs root ->88<=w2n bs ->w2n buf<=w2n tx ->
reached clear_storage en storage_clear_delete_call caller ->
band_frame en caller bs root log buf.
Proof.
intros Map (Ready & Reads & Floor & Linked) Order Key High After (_ & _ & Bt & Tk) Low EndBuf At.
set(P:=fun s=>band_frame en s bs root log buf).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Old a A;rewrite(f_equal fst Data:memory t=memory s);exact(Old a A). }
assert(Seed:P en)by(intros a A;reflexivity).
assert(Range:forall a,protected_band bs root log buf a ->w2n bs<=w2n a /\w2n a+8<=w2n tx /\
(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a)).
{ intros a [Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site storage_clear_delete_call=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en storage_clear_delete_call caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "htab_set") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables & Indexes & Ordered & Links & _).
pose proof(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl (conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
pose proof(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter)as Arg.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first spec tab (proj1 Tz) Member Field)
as(hp & row & H & Hi & Id & _ & R & _).
pose proof(proj1(proj2(proj2 Tz))spec tab Member Field)as Above.
subst tab.
pose proof(ready_segments_below z hp row (table_address row) 88 R (or_introl(conj eq_refl eq_refl)))as Top.
set(X:=fun b len=>b=bs /\len=w2n tx-w2n bs).
assert(A:apart_from X row).
{ intros b len c n0 [-> ->] Seg;pose proof(reusable_segment_above_address z hp row c n0 R Seg).
unfold segment_apart;lia. }
intros a B;destruct(Range a B)as(L & U & _).
refine(eq_trans _ (Live a B)).
exact(reusable_set_segment z t hp row (block_key_address bs) (n2w 1) ret R H Hi (path_mapped _ _ _ _ Map Entered) T Arg V Run bs (w2n tx-w2n bs) a
Low ltac:(lia) ltac:(lia) (proj1(apart_as_segments X row)A _ _ (conj eq_refl eq_refl)) ltac:(unfold contained_word;lia)).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
intros a B;exact(eq_trans(Words a(proj2(proj2(Range a B))))(Live a B)).
Qed.
End Qdvb.

Module Qdvc.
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
Import QacD QczM Qa5R Q6F Qaq1 QT QHG QU QZ QaE QQ QJ QaH Qqy QN Qam Qar Qaz Qad Qb2 Qae.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Import ListNotations.

Theorem journal_write_band {F}(s t:state 64 F)bs (tx:word 64) log hp target key ret tab buf:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->
has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->
outer_seed s bs tab ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(table_address target) ->
((exists val,mixed_query s hp target key /\has_word s(strlit "value")val /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(exists root start n,mapped start /\reached root start(function_body guestFn_jdel)s /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
band_frame s t bs tab log buf.
Proof.
intros M H Fit J Cap Tr T K (_ & _ & Bt & Tk) Low Gap After EndBuf Upper Run.
assert(OH:w2n(table_address target)<=w2n hp).
{ pose proof(ready_segments_below s hp target (table_address target) 88 (proj1 Tr) (or_introl(conj eq_refl eq_refl)));lia. }
set(post:=(n2w(w2n log+journal_bytes):word 64)).
assert(Post:w2n post=w2n log+journal_bytes)by(unfold post;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
set(X:=fun (b:word 64) len=>(b=log /\len=journal_bytes) \/(b=bs /\len=w2n log-w2n bs) \/ (b=post /\len=w2n buf-w2n post)).
assert(Size:24<=journal_bytes)by(vm_compute;discriminate).
assert(Bounds:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [[-> ->]|[[-> ->]|[-> ->]]];lia. }
assert(Group:forall r,reusable_instance_ready s hp r ->w2n tx<=w2n(table_address r) ->reusable_instance_group s hp X [r]).
{ intros r R Above;split.
- intros q [<-|[]];split;[exact R|].
intros b len c n Own Seg;pose proof(reusable_segment_above_address s hp r c n R Seg).
unfold segment_apart;destruct Own as[[-> ->]|[[-> ->]|[-> ->]]];lia.
- intros q u [<-|[]] [<-|[]] Ne;contradiction. }
assert(Keep:forall b len a,X b len ->segment_apart b len log journal_bytes ->contained_word b len a ->memory t a=memory s a).
{ destruct Run as[(val & Q & V & Run)|(root & start & n & Ms & At & N & Run)].
- destruct(mixed_jset_group s t hp log target key val ret X [] M H Fit J Cap Tr Q T K V
(Group target (proj1 Tr) Upper) ltac:(intros q []) Bounds (or_introl(conj eq_refl eq_refl)) Run)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Save & _);exact Save.
- destruct(jdel_group root start s t hp log target key n ret X [] Ms At H Fit J Cap N Tr T K
(Group target (proj1 Tr) Upper) ltac:(intros q []) Bounds (or_introl(conj eq_refl eq_refl)) Run)
as(_ & _ & _ & _ & Save);exact Save. }
intros a [Inside|[-> | -> ]].
- apply(Keep post (w2n buf-w2n post));[right;right;auto|unfold segment_apart;lia|unfold contained_word;lia].
- apply(Keep bs (w2n log-w2n bs));[right;left;auto|unfold segment_apart;lia|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- apply(Keep bs (w2n log-w2n bs));[right;left;auto|unfold segment_apart;lia|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qdvc.

Module QcXV.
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
Import Qdvc Qjw Q6F Qaq1 QiY QY QT Qzy QyY QU QpJ QaE QQ Qab QJ QbL Qoy Qaa QN Qar QG Qaz QaJ Qgo Qbe QaS.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition spec:=Build_record_table 16 20 24 32.

Theorem account_journal_band (start en s t:S) ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached QG.entry_call start commit en ->has_word en(strlit "addr")key ->
reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->
transaction_fields_after_record s tx ->readable_key bs tx msg fence first s key ->
Rows s ->outer_seed s bs root ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->band_frame s t bs root log buf.
Proof.
intros Rows M Before Low After At Addr Site Run Fields Read R Seed Base Fit Above EndBuf.
destruct R as(prior & (rn & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & _) & _).
pose proof Lay as(H & Al & Lim & _ & _ & _ & _ & _ & _ & Ts & _ & Bind & _ & Gr & _).
destruct D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
destruct(commit_jset_operands en s tx Code Site Ts)as(tab & arg & value & Dom & Slot & T & K & V).
pose proof(modify_state_commit_journal_key en s key Code Addr Site)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord key))in Exact.
assert(arg=key)by(unfold has_word in K;rewrite Exact in K;now injection K).
subst arg.
assert(Member:List.In spec tx_rows)by(right;now left).
pose proof(Fields spec tab Member Slot)as Bound.
destruct(O hp rn H N 16 (or_introl eq_refl))as(r & Sr & Tr & _).
assert(Ar:table_address r=tab)by(rewrite Slot in Sr;injection Sr;auto).
subst tab.
refine(journal_write_band s t bs tx log hp r key ret root buf
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Site)) H Lim J Cap Tr T K Seed Base Fit Above EndBuf ltac:(lia)
(or_introl(ex_intro _ value(conj _ (conj V Run))))).
destruct Read as[Sep|Created].
2:{ left;right;exact(created_key_row s bs tx msg fence first key spec hp r Created Member eq_refl Slot H (proj1 Tr)). }
destruct(row_binding_member s tx tx_rows fresh spec Bind Member)as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
assert(r=actual)by(apply(reusable_address_unique s hp hp r actual (proj1 Tr)(proj1(proj1 Gr actual I)));
pose proof(proj2 Field)as B;change(gas_cell s tx 16=Word(table_address actual))in B;rewrite Slot in B;now injection B).
subst actual;change(table_bytes r=20)in Bytes.
destruct Sep as[Small|High].
- left;right;pose proof Tr as((_ & _ & _ & _ & _ & _ & _ & End & pos & _ & _ & _ & Layout & _) & _).
assert(SmallKey:w2n key+table_bytes r+7<=w2n(table_address r))by lia.
exact(proj2(relative_key_query s (table_address r) hp _ _ _ pos _ key _ _ Layout End Al (or_introl SmallKey))).
- right;rewrite Bytes;exact High.
Qed.

Theorem directory_journal_band (start s t:S) ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:
mapped start ->reached QG.entry_call start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
has_word s(strlit "t")address ->has_word s(strlit "key")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
outer_seed s bs root ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n address ->
band_frame s t bs root log buf.
Proof.
intros M At Run T K (prior & (rn & N & _ & D & _) & _) Seed Base Fit Above EndBuf Floor.
destruct D as(hp & outer & registry & _ & _ & Id & (_ & _ & _ & _ & H & Lim & J & Cap & (Tr & _) & _) & _).
subst address.
exact(journal_write_band s t bs tx log hp outer key ret root buf
(path_mapped _ _ _ _ M At) H Lim J Cap Tr T K Seed Base Fit Above EndBuf Floor
(or_intror(ex_intro _ _ (ex_intro _ _ (ex_intro _ rn (conj M(conj At(conj N Run)))))))).
Qed.
End QcXV.

Module Qdvd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbl Q1I QkM QaUM Qjw Qak5 Qa7c QiY QFl Q1e Qafi QY QT QyY Qa23 QU QpJ QaE QQ Qa6 Qab QNU QJ QhL Qac Qag QdL Qazi QaSC QaH QCh QN Qar QG Qaz Qbv QaJ Qad Qgo Qxt QaS Qwx.
Open Scope N_scope.


Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.



Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaE2 QcXV Qaq1 Q6F.
Theorem commit_journal_protected (start en t:S) floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca root buf:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached QG.entry_call start commit en ->
88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
Rows en -> Cache en ->
(forall u v value,reached commit en clear_storage u ->
R u ->read_indexes u bs tx ->transaction_fields_after_record u tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field u tx spec) ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
outer_seed u bs root ->Rows v /\Cache v /\band_frame u v bs root log buf) ->
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->readable_key bs tx msg fence first en ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
outer_seed en bs root ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_frame en t bs root log buf.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run Seed BsLow GapKey Above EndBuf.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
readable_key bs tx msg fence first st ca /\Rows st /\Cache st /\band_frame en st bs root log buf).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Read & Ru & Cu & Bu);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(created_key_keep u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(transfer_data u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
split;[|intros q B;rewrite E;exact(Bu q B)].
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Read & Ru & Cu & Bu).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(account_journal_preserves start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca
M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv & Cv & _).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
pose proof(account_journal_band start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf ca
M Before Low After At Addr Visit Eval Ordered Read Ru (band_outer _ _ _ _ _ _ Seed Bu) BsLow GapKey Above EndBuf)as Bw.
pose proof(band_frame_trans _ _ _ _ _ _ _ Bu Bw)as Bv.
destruct Read as[Sep|Created].
+ assert(Supported:forall z hp row key,has_word u(strlit "key")key ->
reached jset u (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold has_word in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)
as(New & NewIndexes & NewOrder & NewLinks & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv (conj Cv Bv))))))).
+ destruct(creation_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(created_key_keep u v _ _ _ _ _ _ Own Created))(conj Rv (conj Cv Bv))))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
destruct(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval (band_outer _ _ _ _ _ _ Seed Bu))as(Rv & Cv & Bw).
split;[|exact(conj Rv(conj Cv(band_frame_trans _ _ _ _ _ _ _ Bu Bw)))].
destruct Read as[Sep|Created];[now left|right].
refine(created_key_keep u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 (conj C0 (fun q _=>eq_refl)))))))))as(_ & _ & _ & _ & _ & _ & _ & Result).
exact Result.
Qed.
End Qdvd.

Module Qcpg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaDR QkM QbwK QbwL Qbtf Qbdf QbwM QVW QiY Q1e Qas QY QT QL9 QaKE QU Qbqo QpJ QaE QQ Qa6 Qab QJ Qac Qag Qaa QN Qha QG Qaz QaTL Qbv QaJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import QaE2 Qdvb Q6F Qaq1 QcXV.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L (x:S)=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb (x:S)=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation jdel:=(function_body guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).



 
Theorem clear_protected start u t ret L ws item kb root:
mapped start ->reached QG.entry_call start clear_storage u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->
outer_seed u bs root ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_frame u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run Seed Low Above EndBuf.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x /\Cache ws item kb x).
assert(Same:forall a b:S,memory_globals b=memory_globals a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte (Ra & Ca);split.
- refine(operand_rows a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal (fun m=>m c)(f_equal fst Data))))).
- exact(cache_data_eq a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(returning_storage_clear_cut u t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
intros q B;now rewrite(f_equal fst Early:memory t=memory u).
- assert(Pre:P caller).
{ refine(scan_prefix_layout u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(scan_mark_layout x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv
(path_mapped _ _ _ _ Map Entered) Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z (f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz & Cz).

pose proof Init as(Ready & Reads & Floor & Links).
destruct(indexed_storage_clear_reached_call_with_message u caller storage_clear_delete_call(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(R & Indexes & Ordered & Linked & Whole & Scratch & Message).
pose proof(indexed_transfer_tables_same_data caller z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:gas_cell z tx 32=gas_cell u tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_delete_operands u z tx (proj1(path_mapped _ _ _ _ M Visit)) Seen Ts)
as(tab & addr & _ & Slot & T & K).
rewrite <-Eq in Slot.
pose proof Rz as(prior & (rn & State) & _).
pose proof State as(_ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Field) & _) & _) & _).
rewrite Slot in Field;injection Field as A.
assert(tab=address)by congruence;rewrite H in T,Slot.
assert(High:w2n tx+72<=w2n address).
{ exact(proj1(proj2(proj2 Tz))(Build_record_table 32 20 24 8)address ltac:(do 3 right;now left)Slot). }
pose proof(clear_prefix_band u caller bs pl rows n bo arr tx log builder msg fence first root buf
Map Init Order Key KeyGap After Seed Low EndBuf At)as Bc.
assert(Bz:band_frame u z bs root log buf).
{ intros q B;rewrite(f_equal (@memory 64 _) Entry:memory z=memory caller);exact(Bc q B). }
pose proof(directory_journal_band start z last value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L root buf addr
M Path Eval T K Rz (band_outer _ _ _ _ _ _ Seed Bz) Low KeyGap Above EndBuf ltac:(lia))as Bl.
intros q B;rewrite(f_equal (@memory 64 _) Exit:memory t=memory last).
exact(eq_trans(Bl q B)(Bz q B)).
Qed.
Import Qdvd QatB.
Theorem commit_protected start u t ret ca L ws item kb root:
mapped start ->reached QG.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
has_word u(strlit "addr")ca ->readable_key bs tx msg fence first u ca ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
outer_seed u bs root ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_frame u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order High After (RM & Index & Floor & All) Key Ru Cu Arg Read Run Seed Low Above EndBuf.
pose proof Ru as(_ & (_ & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(commit_journal_protected start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca root buf
M Visit ltac:(lia) Base Span Gap Ru Cu _ (path_mapped _ _ _ _ M Visit) RM Index Floor All Order Key Before After J Cap Arg Read Run Seed Low High Above EndBuf).
intros x y v Site R I F Links Installed Rx Cx Eval Sx.
destruct(clear_layout bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M (reached_trans _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After (conj R(conj I(conj F Links))) Installed Rx Cx Eval)as(Ry & Cy).
refine(conj Ry(conj Cy _)).
exact(clear_protected start x y v L ws item kb root M (reached_trans _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After (conj R(conj I(conj F Links))) Installed Rx Cx Eval Sx Low Above EndBuf).
Qed.
End Loss.
End Qcpg.

Module QcXW.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import QkM QaO7 QaBA QatA Qa9U Qjw QbgK QatB QaPb Qa3d Qavz Qaus QLr QhY QiY QaY8 QaxO QxP Qc1 QrK Qbdg QbMV Qafi QE7 Qas QT Qyj QU QdM Qap Qak QHp Qq1 QaE QQ QcP Qa6 QeT Qab Qai QeM Qaf QJ Qc9 Qaa QN Qha QG Qaz Qbv Qao Qwx QaG4 QVx.
Import Qabj.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Import QaK QTN Qad QY Qcpg Qbtv QbAK QaE2 QamY Qaq1 Q6F QaUS QaQ Qi5 QkH QZ Qjw QbIA.
Theorem transfer_protected input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient root region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->Step en ->R en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/created_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists ev,active_child origin ev) ->
outer_seed en bs root ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning en bs tx msg fence first(band_owns region bs buf) ->
runtime_tables_owning fin bs tx msg fence first(band_owns region bs buf) /\
band_frame en fin bs root log buf.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Good (ev & Ev) Seed0 BaseBs Above EndBuf Rt.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>band_frame en x bs root log buf /\ Step x /\ R x /\ transfer_step en x bs tx msg fence first).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,QkM.cache_prefix origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Qc9.witness_cache_after_workspaces start ws).
{ intros ws item Prefix;destruct Layout as(w & row & _ & W & _ & _ & _ & C & _).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin).
2:{ destruct Done as(Band & _ & _ & W);exact(conj(proj1(proj2 W _ Rt))Band). }
apply(transfer_heap_keys en fin P value M (conj (fun q _=>eq_refl)(conj Initial(conj Live (transfer_data en en bs tx msg fence first eq_refl eq_refl eq_refl)))));[| | | | |exact Whole].
- intros x y Same Domain Byte (Bx & Old & Tables & Word);split.
{ intros a A;rewrite(f_equal fst Same:memory y=memory x);exact(Bx a A). }
split.
{ apply(layout_move origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ exact(transfer_trans en x y bs tx msg fence first Word (transfer_data x y bs tx msg fence first Same Domain Byte)).
- intros x (_ & _ & (Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My (Bx & Old & (Tables & Idx & Floor & Links) & Word) Frame Upper Keys;split.
{ intros a A;destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
destruct Tables as(hp' & os & fs & wm & Ptr' & _ & _ & _ & TF & FM & MF & FH & _).
unfold heap_ptr_at in Ptr,Ptr';rewrite Ptr in Ptr';injection Ptr' as <-.
destruct Seed0 as(_ & _ & Bt & Tk).
rewrite Below;[exact(Bx a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte (fun a _=>Below a) Upper)
Sponge (proj1(Work ws item Prefix)) Before After Rows Cache). }
split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ pose proof(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(transfer_trans en x y bs tx msg fence first Word (conj _ (relocation_heap x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(covered_frame x y tx msg hp top Ptr Pt (proj1 Span)
Dom Byte (marked_links x tx Links) _).
exact(record_frame_heap x y bs pl rows n bo arr tx log builder msg fence first hp Tables (proj1 Post)
Ptr Dom Byte (fun a _=>Early a)).
- intros site args Here x body ls rt r y At (Bx & Old & Tables & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:preserves_reservations en z bs tx msg fence first).
{ intros X V;exact(preserve_reservations_frame x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_block_account_key bs key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\transfer_step z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+ exact(proj1(separated_creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+ exact(conj(covered_getter input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)
(getter_relocation input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(created_getter_transfer input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ assert(Bz:band_frame en z bs root log buf)by exact Bx.
pose proof(band_outer _ _ _ _ _ _ Seed0 Bz)as Sz.
pose proof(Oz _ Rt)as Rz.
pose proof(proj1 Tz)as RM.
pose proof(proj1(proj2 Tz))as Ix.
apply(band_frame_trans en z y bs root log buf Bz).
destruct Safe as[Sep|New].
- assert(Mode:lookup_key z bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key (conj RM Ix) Small)|now left]. }
destruct(key_facts_of_lookup z bs tx key Ix Mode)as(Kp & Kb).
exact(proj2(account_band input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time RM Sponge key Kp Kb Addr Rz Sz High ltac:(lia) EndBuf)).
- destruct(created_key_reads z bs tx msg fence first key New Ix)as(Tx & Bl).
exact(proj2(resident_account_band input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time RM Sponge key Tx Bl Addr Rz Sz High ltac:(lia) EndBuf)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
exact(transfer_getter_layout input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys (reached_trans _ _ _ _ _ _ FromSys Seen) Releases Saved Run Time (Work ws item Prefix) Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(transfer_trans en x y bs tx msg fence first Word
(transfer_trans x z y bs tx msg fence first (transfer_data x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen (Bu & Old & Ready & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K)]. }
destruct(readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Upper).
assert(Both:band_frame u last bs root log buf /\Step last).
{ pose proof(transfer_table_bindings_at_reached en u move (function_body guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,has_word u(strlit "addr")key /\readable_key bs tx msg fence first u key).
{ destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)]. }
destruct Addr as(key & A & Read).
split.
{ destruct(destruct_common_rows origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)
as(ws & item & L & Placed & Gap & Rest & Prefix).
destruct(cache_slot_below_block origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
destruct(Old ws item L Placed Gap Rest Prefix)as(Rows & Cache).
exact(commit_protected bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb root
Map (reached_trans _ _ _ _ _ _ Root Seen) Base Span (proj1 Gap) Order High After Ready K Rows Cache A Read Run
(band_outer _ _ _ _ _ _ Seed0 Bu) BaseBs Above EndBuf). }
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct(cache_slot_below_block origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map (reached_trans _ _ _ _ _ _ Root Seen) Base Span (proj1 Gap) Order High After Ready K Rows Cache A Read Run). }
split;[exact(band_frame_trans en u last bs root log buf Bu (proj1 Both))|split;[exact(proj2 Both)|]].
exact(conj New(transfer_trans en u last bs tx msg fence first Word Upper)).
Qed.
End QcXW.

Module Qdve.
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
Import Q2U Qpu Qa3d Qaus Q2V QaC9 QaBB QiY Qc1 QrK QccV QjU Qh4 QfE Qas QT Qah QU Qav Qap QaT QaV Qak Qbb Qq1 QaE QKm Qcb Qbr QQ Qa6 Qab Qai Qdc Qaf Qan QxN QJ Qac Qag Qaa QN Qha Qa7 QG Qaz Qbv.
Import Qabj.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Import QcXW QamY QaE2 Qaq1 Q6F QTN QaK.
Theorem move_packet_protected input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient anchor region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
Step en ->
log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists ev,active_child origin ev) ->
outer_seed anchor bs tab ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf en ->
band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Packet Ev Seed Low Above EndBuf (Own & Bx).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.QxN.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good move_initialized Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(AboveKey:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(transfer_protected input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient tab region
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR (or_introl RR) Order Buf Before BeforeTx Log Cap0 Packet Ev (band_outer _ _ _ _ _ _ Seed Bx) Low Above EndBuf Own)as(Rt & Post).
exact(conj Rt(band_frame_trans _ _ _ _ _ _ _ Bx Post)).
Qed.

Theorem destruct_move_protected input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower anchor region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
outer_seed anchor bs tab ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf x ->
band_state anchor bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Good Seed Low Above EndBuf Band.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(indexed_transfer_tables_same_data s h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Init)as Ih.
destruct(readable_move_input input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq (bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")after_init_name opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ (proj1 Mh) Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
exact(move_packet_protected input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key (ev+n2w 240)%w anchor region tab
D Sys (reached_trans _ _ _ _ _ _ Hit Into) Layout U P Call Bound
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
Good (ex_intro _ ev (proj1(proj1(proj1(proj2(proj2 B)))))) Seed Low Above EndBuf
(band_state_frame anchor x y bs tx msg fence first region tab log buf eq_refl Band)).
Qed.
End Qdve.

Module Qdvf.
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
Import Qpu QamY Qabj Qacl QaBa QaLm Qbtg QaxM QaAj QTN Q6F Qaq1 QaFA QiY Qc1 Qa5Q QrK QjU Qas QY QT Qah Qcm Qap QaT QZ Qih QaK Qak QaE QQ Qa6 QcQ Qab Qai Qan QJ Qac Qaa QN Qha Qa7 QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_emit_protected input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Low EndBuf (R & _) (Rx & Old).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(lreach_reached _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

pose proof(emit_relocation_step input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into))as Path.
pose proof(proj1(proj1 Good) ev Ev)as Res.
split.
- refine(saved_emitter input ctxt initial k s y z ev rec bs tx msg fence first v D M0 Path Fr Ex Packet Res Header _ Call _ R).
intros owns Rt;exact(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns Rt))).
- apply(band_frame_trans head x z bs tab log buf Old).
intros q W.
destruct Seed as(_ & _ & BaseTab & Key).
assert(LowQ:w2n q+8<=w2n tx).
{ destruct W as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
destruct Rx as(hp & os & fs & wm & H & _ & Max & _ & T & F & G & Top & _).
refine(emitter_older_word input ctxt initial k y z ev hp v q D M0 Path Fr Ex H Max ltac:(lia) _ Call).
refine(separated_vector_frame s y ev rec l q Packet Fr Slot Header _ _).
+ change(w2n hp<=scratchStart)in Max;lia.
+ intros data cap Data Size Small Heap.
destruct(Res l data cap Slot Data Size Small Heap)as(Above & _);lia.
Qed.
End Qdvf.

Module Qdvg.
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
Import QaUS QamY QatA QaKH QbSa Qacl Q6F Qaq1 Qc1 QGm Qdy QcC QY QT QaW QwD Qcm QZ Qaq Qih QaK QH6 Q1m QQ Qg9 Qab Qbz Qan QJ Qhf QLT QaH QN Qg4 Qa7 Qaz Qc7 QhI Qad Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Open Scope N_scope.

Import ListNotations.

Theorem deletion_call_protected {F}(s h x t:state 64 F) ev rec tail bs tx msg fence first hp site args body ls rt ret head region root log buf:
outer_seed head bs root ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
preserves_reservations s x bs tx msg fence first ->
band_state head bs tx msg fence first region root log buf x ->
mapped h ->active_child h ev ->frame_record ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
band_state head bs tx msg fence first region root log buf t.
Proof.
intros Seed Lower EndBuf Pres (Rx & Old) M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qdy.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & Ax).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(setter_keeps_frontier (w2n cursor)y t _ My (ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(setter_keeps_heap_alignment y t _ My (ex_intro _ cursor(conj Py Ax))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).

pose proof Rx as(h0 & os & fs & wm & Ptr & _ & _ & Bt & Tf & Fm & Mf & Fh & _).
unfold heap_ptr_at in Ptr,P;rewrite P in Ptr;injection Ptr as <-.
assert(Frame:forall a,w2n a+8<=w2n tx \/frozen_lookup x cursor bs tx msg(band_owns region bs buf)a ->memory t a=memory x a).
{ intros a A.
refine(deletion_protected_word s y t ev tx msg hp a tab ok on oo oc size stride key (Word val) ret
H Pub Order R Sy Dom (fun p B=>Keep tab Pub p (or_intror(or_intror B))) My Heap T K V Run
(ex_intro _ cursor(conj Py _)) _).
- destruct A as[L|Fz];[lia|exact(frozen_lookup_below x cursor bs tx msg fence first _ Rx P a Fz)].
- intros data len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec (or_introl eq_refl) data len Seg)as(O & Above).
destruct A as[LowA|(old & fresh & warm & L1 & L2 & L3 & Gr & A)];[lia|].
destruct(reserved_lookup_apart x bs tx msg fence first owns data _ (Pres owns Rt) O Above)as(h1 & old' & fresh' & warm' & H1 & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready x cursor r)by(intros r InRow;exact(proj1(proj1 Gr r InRow))).
assert(E1:old=old').
{ apply(equal_memory_rows x x cursor h1 bs _ _ _ eq_refl L1 B1);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact InRow. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows x x cursor h1 tx _ _ _ eq_refl L2 B2);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact InRow. }
assert(E3:warm=warm').
{ apply(equal_memory_rows x x cursor h1 msg _ _ _ eq_refl L3 B3);intros r InRow;[apply Rl|apply Ready];apply in_or_app;right;exact InRow. }
subst old' fresh' warm'.
exact(Apart a A).
}
split.
- refine(reserved_tables_across_layout_frame x t bs tx msg fence first cursor top _ Rx P Pt Al (conj More Cap) _ _ D Byte _).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ intros o f w O F0 W G a A;apply Frame;right;exists o,f,w;auto.
- apply(band_frame_trans head x t bs root log buf Old).
intros a A;apply Frame;left.
destruct Seed as(_ & _ & BaseTab & Key).
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
End Qdvg.

Module Qdvh.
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
Import Qpu Qdvg QamY QaRI Qabj Qacl QaBa QaLm QaAj QaoS QTN Q6F Qa5P QaFA QaNt QiY Qc1 Qa5Q QrK QLQ QjU Qas QY QT Qah Qcm Qap QaT Qih QaK Qak QaE QQ Qa6 QcQ Qab Qai Qan QJ Qac Qaa Qqy QN Qha Qa7 QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_delete_protected input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
head_orders msg tx s ->remaining_links s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Lower EndBuf Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(proj1(proj1 Good) ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:preserves_reservations s x bs tx msg fence first).
{ refine(before_deletion h x site args (fun u=>preserves_reservations s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(runtime_tables_heap_frame u w bs tx msg fence first owns (Pre owns Rt) Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(emit_relocation_step input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(readable_emit_branch_covered input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h u q argv A C))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s u ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).

pose proof(lreach_reached _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(saved_emitter input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ex Packet Log Header
(preserve_reservations_trans s u y _ _ _ _ _ Pre (preserve_reservations_frame u y _ _ _ _ _ eq_refl)) R). }
destruct(readable_destruct_deletion_input input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(deletion_call_protected s h x z ev rec tail bs tx msg fence first hp site args body ls rt v head region tab log buf
Seed Lower EndBuf Prev Old Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call).
Qed.
End Qdvh.

Module QcDy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qpu Qa3d QccP QccQ Qaus QccR QiY QrK Qas QT Qh3 Qap QaT Qak QaE QQ Qa6 QcQ Qab Qai Qan QJ Qac QN Qa7 QG.
Import QccW QLQ QaoS.
Import Qabj.
Import QccX QTN.
Import QccY.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import QaY Qdu9 Qdva QcXU Qdve Qdvf Qdvh QcXS QamY QbIX QaG5 Qacl Q6F Qaz QkC Qc5 Qgh QaK QaH.
Section Sites.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem destruct_protected input ctxt s0 k sys t lower root stack ev rec tail l a b head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
head_orders msg tx s ->remaining_links s tx ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
outer_seed head bs tab ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
let C:=band_state head bs tx msg fence first region tab log buf in C s ->C t.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Seed Low High Above EndBuf C Initial.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
refine(simple2_band_dispatch 255 (or_intror(or_introl eq_refl)) main sys s t ev rec head bs tx msg fence first region tab log buf
(proj1 St) Site Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Seed (proj2 Order) EndBuf _ Run).
intros h y r Hit Eq Eval Good.
change(reached main sys opcode h)in Hit.
change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1 St))).
enough(Done:Step y /\C y)by exact(proj2 Done).
refine(destruct_flow h y ev (fun u=>Step u /\C u) r lower (path_mapped _ _ _ _ M Hit) Ev Fr _ _ _ Eval Good End).
- intros x z Mx Move (Old & Bx);split.
+ exact(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+ exact(band_operand head x z bs tx msg fence first region tab log buf Seed (proj2 Order) EndBuf Move Bx).
- intros site f args x body ls rt v z Name At Here (Old & Bx) En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
split.
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(destruct_warm_layout s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(destruct_alive_layout input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(destruct_getter_layout input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(destruct_move_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(destruct_emit_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(destruct_deletion_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
}
assert(RM:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet (proj1(proj1 St)))
as(ws & item & items & Placed & Gap0 & Rows & Prefix).
destruct(Old ws item items Placed Gap0 Rows Prefix)as((_ & (_ & _ & _ & _ & _ & R & _) & _) & _);exact R. }
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ destruct(destruct_warm_site h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args Mh Bh At Here)as(Bal & _).
assert(W:message_warm_order x msg).
{ destruct(proj1(proj2(proj2 B)))as(_ & _ & (p & A & B0 & _) & L1 & L2).
destruct(proj1(proj2(proj2 Bal)))as(_ & _ & (q & A' & B' & _) & L1' & L2').
unfold message_warm_order;rewrite <-L1',<-L2',<-A',<-B',A,B0,L1,L2;exact(proj1 Orders). }
exact(destruct_warm_protected s bs pl rows n bo arr tx log buf msg fence first Before After head region tab h x z root stack ev rec tail l a b site args body ls rt v
Mh Bh At Here En Call Low W Seed High EndBuf Bx).
+ exact(destruct_alive_protected input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia) EndBuf RM Mh Bh At Here En Call Bx).
+ exact(destruct_getter_protected input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia) EndBuf RM Mh Bh Eq Loc Order At Here En Call Bound Bx).
+ exact(destruct_move_protected input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old Packet Seed Low Above EndBuf Bx).
+ exact(destruct_emit_protected input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Seed (proj2 Order) EndBuf Initial Bx).
+ exact(destruct_delete_protected input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Seed (proj2 Order) EndBuf Bx).
- split;[|exact(band_state_frame head s h bs tx msg fence first region tab log buf Eq Initial)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Sites.
End QcDy.

Module QcXX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbiS QlA Qbqd Qcx QFM Q1J QKV Qabj QbiX QaoS QaB0 QhY QbbB QTN Q7v QqJ QQg QasX QzI Qamj Qbs2 Qa5P Qbk9 QWX QbnM Qbtd QaXR Qbla QbgL Qbe5 Qavx QbgM Qbk8 Qagn QbiV QbnL QbkX Qbql QrK Q1g QaJ7 Qbqs Qgu Qas QY QT Qav QMy QfD QhB QiD Qiy Qap QdR QaT QZ Qbf QcY QaK Qak Qtm QaE Qp9 Qlo QqL QQ QbO Qpg Qab Qai QJ Qac Qaa QN QG Qaz Qgo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Import QaO QcDy QamY Q6F QbAL.
Import ListNotations.
Theorem band_destruct_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->outer_seed head bs tab ->88<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved Seed Low High Above EndBuf Initial.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc & Marks & _).
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
exact(destruct_protected s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak head region tab D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Fetch Call Seed Low High Above EndBuf Initial).
Qed.

Theorem band_without_destruct input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
head_orders msg tx x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
88<=w2n bs ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_pending [255;85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Orders Good Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=255))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
exact(band_destruct_dispatch input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After
(orders_memory msg tx x en eq_refl Orders)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read) Seed Low KeyGap LogBuf EndBuf Ia).
Qed.
End QcXX.

Module Qbtw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QKV QaDY Qawj QbgW Q7v QQs Q89 QbSC QUC QaxN Qa5J QrK QaXM Qas QT Qh3 Qdm Qap Qaq QaK Qcq QFt QRx QaE QbS Qa4 QWV QbC Qku QaL QQ QcP QmN Qa6 Qab Qai Qer Qp6 QJ QaY Qac Qag QmK Qaa QN QG Qaz Qlm Qay Qa8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import QamY QbIX Qa7e Qaq1 Q6F Q5O.
Lemma band_refund {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
refund_path x y ->band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf Path.
induction Path as[x y Op|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- exact(band_operand head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Op).
- exact(band_stack stmt x y ev rec fuel r head bs tx msg fence first region tab log buf Seed Gap EndBuf Check M Fr St Run Flow).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Bt & _).
refine(band_low head x y bs tx msg fence first region tab log buf Seed Gap EndBuf D Bt _ Low).
intros k I;apply Keys;cbn in I;repeat destruct I as[<-|I];try discriminate;contradiction.
- intro R;exact(J(IH R)).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma quiet_band_exit head region tab input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qdm.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
outer_seed head bs tab ->w2n buf<=w2n tx ->
let W:=band_state head bs tx msg fence first region tab log buf in
(forall pre rr,evaluate(started_prefix(function_body f0),h)=(rr,pre) ->launch_flow rr ->
Live ev rec (ev+n2w 112)%w pre ->W pre) ->
(forall pre en mid,evaluate(started_prefix(function_body f0),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f0)h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->(exists v,r=Some(panSem.Return v)) ->state_frame t=state_frame mid ->W mid) ->
W t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Outer EndBuf W Write Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(quiet_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec (ev+n2w 112)%w pre ->W pre ->rejection_tail pre t ev ->
W t /\driver_stack_placed t).
{ intros pre ((Watch & _) & _) L Tail.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(band_refund head pre t bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf Path L)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))QFt.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(checked_call_post op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(band_state_frame head mid t bs tx msg fence first region tab log buf (One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L (Write pre None Run I LiveP) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E No)as Depth.
exact(proj1(Reject pre LiveP (Write pre None Run I LiveP) (rejection_tail_sound h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:W t /\driver_stack_placed t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(checked_throw op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L);exact(Reject t LiveP (Write t _ Early eq_refl LiveP)(rejection_tail_same t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP (Write pre None Run I LiveP) (throw_generic_tail h pre en mid t f0 ev exn Mh Run Data R A (ex_intro _ empty Empty) Ga E F)).
Qed.
End Loss.
End Qbtw.

Module QcXY.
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
Import Qaw Qcx QaPb QbgW QhY Qc1 QrK QE7 Qas QnR QaE QiL QuW Qdh QjS Qbh QN Qam Qad Qae.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QamY Qaq1 Q6F QZ Qaz.
Lemma world_launch_band (start origin x z:S) region tab hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall ws item,live_cache x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
outer_seed origin bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state origin bs tx msg fence first region tab log buf x ->
band_state origin bs tx msg fence first region tab log buf z.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep
(ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows) (_ & _ & Bt & Tk) High EndBuf (Rx & Old).
pose proof(Keep ws item (proj1 Cache))as Mem.
destruct(cache_slot_below_block x ws bs item (proj1 Cache) Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & _).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- refine(layout_reservations x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay T Al Span Bs Ts D B0 _ _ Rx).
intros a A;apply Mem;[pose proof(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)].
- intros a A;rewrite Mem;[exact(Old a A)| |].
all:destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcXY.

Module Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qik Q1I Qabj Qaus QOU QaAh Qas QT Qah QU Q4y Qee QaT Qjf QaE Qa4 Qahf QQ QbO QaN Qer Qct QJ Qac Qag Qlp QmC Qqy QN QaF Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QamY Qa7e Q6F Qaz.
Lemma launch_band_dispatch (s u:S) head region tab op bs tx log buf msg fence first:
let Q:=band_state head bs tx msg fence first region tab log buf in
mapped s ->outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
(forall h t r,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
finish_or_error r ->(forall v,r=Some(panSem.Return v) ->state_frame u=state_frame t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t)) ->
Q u.
Proof.
intros Q M Seed Order EndBuf K Fetch Call Step.
destruct(source_work_total statement_steps frame_dispatch_call s)as(j & W).
pose proof(reached_dispatch_entry _ s s u(n2w op)(proj1 M)(reached_root _ _) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(dispatch_entry s(n2w op))=guest_table)by exact(proj1 M).
destruct(frame_call_execution s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- assert(Body:exists h t value,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return value),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_return _ s _ z op rv C Cen Hop DL Run)|exact(call_handler_return4 _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h & t & v & At & En & Hr & Fin).
exact(band_state_frame head t (set_locals (locals s) z) bs tx msg fence first region tab log buf Fin (proj1(Step h t _ At En Hr I (fun _ _=>Fin)))).
- assert(Body:exists h t,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_exception _ s _ z op exn C Cen Hop DL Run)|exact(call_handler_exception4 _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(mapped_preserved _ (dispatch_entry s(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(band_state_frame head t entry bs tx msg fence first region tab log buf Fin Layout)as InBand.
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(band_state_frame head last u bs tx msg fence first region tab log buf End).
refine(band_low head entry last bs tx msg fence first region tab log buf Seed Order EndBuf D B _ _ InBand).
+ intros key I;apply Keys;exact I.
+ intros q Bound;apply Words;lia.
Qed.
End Qcph.

Module Qdvi.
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
Import QaAk QaO8 QaoS Qawj QbgW QaL7 Qaxr QhY QbiR Qahj QOU QbeY Qa9P QbEc QcdY QWX QaB2 Q46 Qbs8 QrK QaGA QcdZ QbAp Qas QY QT Qdm Qap QaT Qbg Qdl QaK Qjf Qtm QaE Qp9 QbC QQ QaR QbO Qab QsZ Qai QJ QaY Qac QmK Qaa QN QG Qaz Qad Qae.
Import Qcd0.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcq Qay Qku Qa6 Qaq Qbtw QcXY Qcph QamY Q6F QbC Qlm.
Theorem quiet_dispatch_band anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=244 \/op=250) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n sponge_frontier<=w2n pl ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
outer_seed anchor bs tab ->w2n buf<=w2n tx ->
let I0:=band_state anchor bs tx msg fence first region tab log buf in
(forall h pre r ev rec,reached main sys(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(started_prefix(function_body(opcode_decl op)),h)=(r,pre) ->launch_flow r ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qdm.executing_stack_state s ev rec ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
storage_key_order bs tx ->I0 pre) ->I0 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (_ & Marks & _)
Layout SP (stop & Hstop & Al & Lim) Seed EndBuf I0 PrefixProof.
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_band_dispatch s t anchor region tab op bs tx log buf msg fence first
Ms Seed (proj2 Order) EndBuf ltac:(tauto) Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(quiet_band_exit s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab input ctxt s0 k sys lower h y (opcode_decl op) r ev rec kb D Root
(reached_trans _ _ _ _ _ _ Site Hit) U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X) Layout (ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)) Seed EndBuf _ _).
{ intros pre rr Prefix Fl _.
exact(PrefixProof h pre rr ev rec (reached_trans _ _ _ _ _ _ Site Hit) Eq Prefix Fl Buf Arena Ms Fr Sep
(proj1 X) (ex_intro _ aa(ex_intro _ ak L)) Order). }
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Held (value & Result) ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(lookup_failure_impossible input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(reduce_lookup s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(reduce_price s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(quiet_setup_failure s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout
(ex_intro _ aa(ex_intro _ ak L)) h (opcode_decl op) pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Mark) & Msg & High) & _).
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Stack)as St.
assert(Log:log_between en ev rec).
{ unfold log_between,gas_cell;rewrite <-(f_equal fst Data:memory pre=memory en).
exact(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 X))))). }
pose proof(reached_message_site en mid ev rec (proj1 Men) Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:current_chain en ev rec tail).
{ exact(conj (proj1(proj1 St))(conj (proj1(proj2(proj1 St)))
(spill_chain_memory pre en ev rec _ (eq_sym(f_equal fst Data))
(upper_spill s pre ev rec tail root stack Chain N Up)))). }
pose proof(child_entry_at en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(quiet_launch_keys en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w & q & items & _ & PW & _ & _ & Cache & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:heap_ptr_at mid stop).
{ change(heap_ptr_at(state_frame mid)stop);rewrite <-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(child_heap_growth en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
refine(world_launch_band start anchor pre mid region tab top stop bs pl rows n bo arr tx log buf address msg fence first lo kb
Htop Hz Al (conj Growth Lim) _ _ _ Before After _ LayoutPre Seed KeyGap EndBuf Held).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key Ikey;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key Ikey).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache) Live)as(-> & ->).
destruct Live as(_ & _ & _ & _ & _ & World & _).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(world_startup input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia) He HighTop a0 Above Below).
Qed.
End Qdvi.

Module Qdvj.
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
Import Qaw QaPS QaGY Qa3 QIA Qalg Qb8 QY QT QU QnR QlT QQ QbL Qalz QkB QAU QarL Qbh QaH QaQ QN Qam Qar Qke QaJ Qpt Qad QaX Qbe QaS Qb2.
Open Scope N_scope.

Local Abbreviation setter := (function_body guestFn_htab_set).

Local Opaque evaluate guest_table guestAst.

Import QaOf Q6F QZ Qaz.
Theorem warm_outer_peer {F}(s t:state 64 F)bs tx msg fence first r hp key value ret tab (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
outer_seed s bs tab ->gas_cell t tab 56=gas_cell s tab 56.
Proof.
intros BsOwn TxOwn FenceOwn M (h0 & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Row H Q ArgD Key Val Run (Outer & _ & Bt & Tk).
pose proof(heap_fold s hp h0 H Ptr)as E;subst h0.
destruct(warm_binding_spec s msg r Slot)as(spec & Member & AtSlot).
destruct(row_binding_member s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(reusable_address_unique s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(reusable_set_segment s t hp r key value ret (proj1 Row) H Max M ArgD Key Val Run)as Keep.
destruct(List.Forall2_app_inv_l _ _ Block)as(prefix & tail & Pre & Last & Eold).
destruct(row_binding_member s bs block_rows prefix (Build_record_table 32 20 24 32)
Pre ltac:(right;right;right;left;reflexivity))as(l & q & u & Eq0 & ((_ & Qs) & _)).
change(gas_cell s bs 32=Word(table_address q))in Qs.
assert(Addr:table_address q=tab)by congruence.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq0;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:table_address r<>table_address q)by(intro Bad;exact(nodup_app_distinct (old++fresh) warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base & _ & Str & Rep).
assert(Seg:instance_segments q tab 88)by(left;auto).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str tab 88 Seg)as(Low & Size & End).
exact(Keep tab 88 (tab+n2w 56)%w Low Size End (proj1(apart_as_segments _ _)Peer tab 88 Seg)
ltac:(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)).
Qed.
End Qdvj.

Module QcDz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qaw QaA QlA QkF QRH Qaur QbkW QFl Qa9J QaOf Qas QY QT QQQ Qrd QU QOk Qh3 QdR Qaq QaE QQ Qg0 QJI Qbz Qac QqM QbE Q2b Qbx Quz QaQ QN Qar Qke QaJ Qc7 QhI Qad Qb2 Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import alignment.

Import ListNotations.

Import QOU Qhq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qam QamY QaE2 Qdvj Q6F QaUS Qaq1 Qaz QfO QZ.
Lemma launch_warm_band head region outer buf (s t:S) ev rec addr ret bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->mapped s ->
message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
warm_relative_key s (load_table(memory s)ev 168) addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros Fr M Setup RelKey Addr Run Seed Gap EndBuf (Rt & Old).
set(owns:=band_owns region bs buf)in *.
pose proof Setup as(_ & _ & (Ev & _) & _ & r & b & Tables & (floor & Rows) & (A & B)).
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)
as(hp & H & Al & Lim & Pa & Pb & Wa & Wb & Row & _).
assert(S168:gas_cell s ev 168=Word(table_address r))by(rewrite Pa;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address r))by(rewrite Pa,A;apply load_cell_word).
destruct RelKey as(start & Start & Rel).
rewrite <-Pa in Rel;unfold heap_ptr_at in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & OrdEnd & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold load_table in Rel;unfold gas_cell in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
assert(Ft:state_frame t=state_frame fin)by exact(eq_trans EndFrame Inner).
pose proof(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(warm_set_owned en fin bs tx msg fence first r hp addr (n2w 1) rv O BsR TxR MsgR Men
(owning_state_frame s en bs tx msg fence first O eq_refl RO) (or_introl S152) RowEn H Rel eq_refl eq_refl eq_refl SetCall)
as(Post & Keep & _).
split.
- exact(runtime_table_restriction t bs tx msg fence first O owns(fun b len I=>or_introl I)
(owning_state_frame fin t bs tx msg fence first O Ft Post)).
- pose proof(band_outer head s bs outer log buf Seed Old)as Now.
assert(Se:outer_seed en bs outer)by exact Now.
pose proof(warm_outer_peer en fin bs tx msg fence first r hp addr (n2w 1) rv outer O BsR TxR MsgR Men
(owning_state_frame s en bs tx msg fence first O eq_refl RO) (or_introl S152) RowEn H Rel eq_refl eq_refl eq_refl SetCall Se)as Root.
pose proof(band_end_exact buf EndBuf)as Exact.
apply(band_frame_trans head s t bs outer log buf Old).
intros q A0;rewrite(f_equal memory Ft:memory t=memory fin).
destruct A0 as[Inside|[-> | -> ]].
+ apply(Keep (block_key_address bs)(receipt_region_size (block_key_address bs)(band_end buf)));[left;right;auto|].
unfold contained_word,receipt_region_size;lia.
+ apply(Keep bs 80 _ BsR);unfold contained_word;destruct Seed as(_ & _ & Bt & Tk).
rewrite frame_slot_offset by(pose proof(w2n_lt log);lia);lia.
+ exact Root.
Qed.
Import QQs QUC QaDU QbMW QrK Q1g Qas QT Qkz Qdm Qap Qak QaE QGn QQ Qa6 QjA Qab Qai Qan QJ QaY QmK Qaa QN QG Qaz Qao.
Import QwW.
Import QaPc QbYg QOU Q46 Qay Qku Qaq Qa4.
Lemma launch_warm_call_band head region outer (x z:state 64 HostMemory.HostMemory) ev rec args p ls rt r bs pl rows n bo arr tx log buf msg fence first:
mapped x ->frame_record ev ->guest_arenas x ->executing_stack_state x ev rec ->
root_driver_memory x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
setup_key (set_locals ls(dec_clock x)) ev ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->
band_state head bs tx msg fence first region outer log buf x ->
band_state head bs tx msg fence first region outer log buf z.
Proof.
intros M Fr Ga Sx Root Enter Body Fl (addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body). }
pose proof(setup_message bs pl rows n bo arr tx log buf msg fence first x en ev rec eq_refl Ga Sx Root)as Setup.
intros Seed Gap EndBuf Old.
exact(launch_warm_band head region outer buf en z ev rec addr rv bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Fr M Setup Rel Arg Body Seed Gap EndBuf (band_state_frame head x en bs tx msg fence first region outer log buf eq_refl Old)).
Qed.
End QcDz.

Module QcDA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QKV Qaur QaTO Q46 Qb4R QrK QpA Qas QT Qig Qaq Qcq QEs QaE Qa4 Qlo QwW Qku QQ QqO Qan QJ QN QG Qao Qay.
Import Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import QOU QaJw Qbk Qxu Qam QU Qdm.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QamY Qaq1 Q6F QZ Qaz Qbe9.
Lemma launch_fresh_band head region tab log buf (x t:S) bs tx msg fence first:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
fresh_step x t ->band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros (_ & _ & Bt & Tk) Gap EndBuf (hp & stop & Frame & _) (Rx & Old).
split;[exact(owning_heap_frame x t _ _ _ _ _ _ hp stop Rx Frame)|].
destruct Rx as(q & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & _).
destruct Frame as[P _ _ _ _ _ _ _ Keep].
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
intros a A;rewrite Keep;[exact(Old a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma launch_expand_band head region tab log buf (start x t:S) ev rec site args p ls rt r bs tx msg fence first:
panSem.code start=guest_table ->reached QG.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
intros (_ & _ & Bt & Tk) Order EndBuf (Rx & Old).
split.
- exact(proj1(launch_expand_packet (fun _ _=>False) start x t ev rec site args _ ls rt _ bs tx msg fence first Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl _ Rx)).
- destruct Rx as(hp & _ & _ & _ & H & _ & Hi & _ & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi.
intros a A;rewrite Low;[exact(Old a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcDA.

Module Qdvk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcDz QcDA QamY Qbtw Q6F Qaz QbIX.
Import QKV QbNd QbIk Q7v Q9L QQs Qak4 Q89 QaWt Qatd QaJw Qa9Q QUC QaDU Qayi Q5O Qaur QaTO Q46 QaoB Qbja QrK Q1g QaH2 Qas QY QT Qkz QYD QRm Qdm Qaq Qb5 Qcq QaE Qlo QbC Qs5 Qef Qku QQ QeT QjA Qab Qan QJ Qac Qag QmK QN QG QwA Qao QadB Qajw Qay Qa8.
Import QOU QaDY Qbe9 Qb5t QaPc.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma quiet_prefix_protected head region tab start h pre f0 r ev rec:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached QG.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qdm.executing_stack_state s ev rec ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->w2n buf<=w2n tx ->
let Layout:=band_state head bs tx msg fence first region tab log buf in Layout s ->
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z)) ->
Tables s ->Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
Init Safe Price Outer BandGap B128 EndBuf Layout StartBand Lookup Seed.
assert(OrderBand:w2n(block_key_address bs)+64<=w2n tx)by lia.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,setup_plain x z ev ->(Links ev x /\Tables x /\target_cells s x ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x z ev msg Saved(target_plain x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa8.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>Layout x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(band_refund head x z bs tx msg fence first region tab log buf Outer OrderBand EndBuf (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(launch_expand_band head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first (proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Outer OrderBand EndBuf Lx0). }
2:{ exact(record_trans s x z rec Rx (record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply member_name_in in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(started_prefix(function_body f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(quiet_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+ assert(Key:setup_key (set_locals ls(dec_clock x)) ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\launch_fn opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0).
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ rewrite <-Fn0 in Visit.
refine(remaining_warm_site opcode h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(setup_masked_argument opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init) site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj (fun _=>Cold) _)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga)) Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(launch_warm_call_band head region tab x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga (proj1(proj2 Wa)) Lx Enter Body Good Key Outer BandGap B128 Lx0). }
2:{ exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(started_prefix(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\Layout y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(band_operand head u y bs tx msg fence first region tab log buf Outer OrderBand EndBuf _ Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(launch_fresh_band head region tab log buf u y bs tx msg fence first Outer OrderBand EndBuf Fresh Su)].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(Pass (band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H StartBand)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun k _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qdvk.

Module Qcpi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH Qy0 Qpu Qb37 Qa66 QFl Qas QT QU QaY3 QaEo Qap QpJ Qak QaE Qi5 Qsl QQ QcP Qa6 Qab Qai QJ QhL Qg2 Qac Qaa QaH QN QG Qaz Qao Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qpu Qcb9 Qa1L QT QU Qap QpJ QZ QaE Qa6 QcQ Qai Qct QJ QaY QN QG Qaz Qay Qae.

Import Qbtv QcXJ QaE2 QamY Q6F Qaq1.
Import QL7 QL8 Qa27 QGn.
Theorem lookup_code_band input ctxt s0 k sys ex ef v lower head region tab buf bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
band_state head bs tx msg fence first region tab log buf ef.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Seed LogBuf EndBuf Prefix RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target).
{ destruct Mode as[H|(A & B)];[now left|right].
exact(conj(heap_account_read_frame true ex en tx target eq_refl A)(heap_block_read_frame ex en bs target eq_refl B)). }


destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Move:forall x y,state_frame y=state_frame x ->
band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y)
by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
pose proof(Move ex en eq_refl Prefix)as Pre.
destruct(account_band input ctxt s0 k en z v1 lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) RMen Sponge target Kp Kb Kaddr
(proj1 Pre)(band_outer head en bs tab log buf Seed (proj2 Pre)) Gap LogBuf EndBuf)as(New & Frame).
assert(CacheZ:band_state head bs tx msg fence first region tab log buf z)
by exact(conj New(band_frame_trans head en z bs tab log buf (proj2 Pre) Frame)).
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(get_code_band en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 head region tab buf
RM2 C2(proj1 Order)Gap After Me2 Sk Body2 Seed LogBuf EndBuf (Move z en2 eq_refl CacheZ))as Cache2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(Move u2 last2 Final(Move z2 u2 eq_refl Cache2)).
Qed.

Import QQs QUC QaDU QbMW QrK Q1g Qas QT Qkz Qdm Qap Qak QaE QGn QQ Qa6 QjA Qab Qai Qan QJ QaY QmK Qaa QN QG Qaz Qao.
Import QwW.
Lemma launch_lookup_band head region tab buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key Seed B1 B2 Old.
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
exact(lookup_code_band input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After Seed B1 B2
(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Old)
RM C Idx Order Addr Mode Run).
Qed.
End Qcpi.

Module QcXZ.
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
Import QaAk QaO8 QaoS Qawj QbgW QaL7 Qaxr QhY QbiR Qahj QOU QbeY Qa9P QbEc QcdY QWX QaB2 Q46 Qbs8 QrK QaGA QcdZ QbAp Qas QY QT Qdm Qap QaT Qbg Qdl QaK Qjf Qtm QaE Qp9 QbC QQ QaR QbO Qab QsZ Qai QJ QaY Qac QmK Qaa QN QG Qaz Qad Qae.
Import Qcd0.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcq Qay Qku Qa6 Qaq Qbtw QcXY Qcph QamY Q6F QbC Qlm.
Import Qdvi Qdvk Qcpi QaDU QQs Qa9Q Q89.
Theorem quiet_band_closed anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=244 \/op=250) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n sponge_frontier<=w2n pl ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
outer_seed anchor bs tab ->w2n buf<=w2n tx ->
let I0:=band_state anchor bs tx msg fence first region tab log buf in
128<=w2n buf ->w2n log<=w2n buf ->I0 s ->I0 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read
Layout SP EndHeap Seed EndBuf I0 B128 LogBuf Initial.
refine(quiet_dispatch_band anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP EndHeap Seed EndBuf _).
intros h pre result ev rec Hit Eq Run Flow Buf Arena Mx Fr Gap St Init Order.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(proj1 Joint)as Ix.
pose proof(conj Ix(conj(proj2 Orders)(proj1(proj2 Read))))as Tables.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(quiet_priced_sites s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h (opcode_decl op) ev rec lower D Root Hit U P Time Floor Order Kind Eq Arena Fr St Init Ix)as Pricing.
refine(proj2(proj2(quiet_prefix_protected s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab start h pre (opcode_decl op) result ev rec Kind (reached_trans _ _ _ _ _ _ Root Hit) Eq Run Flow
Before After M Buf Arena Mx Fr Gap St Init Safe Pricing Seed KeyGap B128 EndBuf Initial _ Tables))).
intros site args x p ls rt v z StX Handles Here AtX Enter RunX Key. split.
- exact(record_lookup input ctxt s0 k sys lower h (opcode_decl op) site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Root Hit U P Time Floor Order Gap StX Handles Here AtX Enter RunX Key).
- exact(launch_lookup_band anchor region tab buf input ctxt s0 k sys lower h (opcode_decl op) site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Root Hit U P Time Floor Order Before KeyGap After Gap StX Handles Here AtX Enter RunX Key Seed LogBuf EndBuf).
Qed.
End QcXZ.

Module QcX0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbiS QlA Qbqd Qcx QFM Q1J QKV Qabj QbiX QaoS QaB0 QhY QbbB QTN Q7v QqJ QQg QasX QzI Qamj Qbs2 Qa5P Qbk9 QWX QbnM Qbtd QaXR Qbla QbgL Qbe5 Qavx QbgM Qbk8 Qagn QbiV QbnL QbkX Qbql QrK Q1g QaJ7 Qbqs Qgu Qas QY QT Qav QMy QfD QhB QiD Qiy Qap QdR QaT QZ Qbf QcY QaK Qak Qtm QaE Qp9 Qlo QqL QQ QbO Qpg Qab Qai QJ Qac Qaa QN QG Qaz Qgo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Import QaO QcDy QamY Q6F QbAL.
Import ListNotations.
Import QaAk QaO8 QaoS Qawj QbgW QaL7 QhY QbiR Qahj QOU QbeY Qa9P QbEc QcdY QWX QaB2 Q46 Qbs8 QrK QaGA QcdZ QbAp Qas QY QT Qdm Qap QaT Qbg Qdl QaK Qjf Qtm QaE Qp9 QbC QQ QaR QbO Qab QsZ Qai QJ QaY Qac QmK Qaa QN QG Qaz Qad Qae.
Import Qcd0.
Import QcXZ Qaxr.
Import alignment.
Theorem band_without_quiet input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
head_orders msg tx x ->w2n sponge_frontier<=w2n pl ->
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
128<=w2n buf ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_pending [244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [255;85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding (stop & H & Al & Lim) Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|[E|Bad]];[apply Ne;auto|apply Ne;auto|exact(Other Bad)]. }
assert(Eq:state_frame en=state_frame x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(path_clock_bound _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(quiet_band_closed head region tab (w2n op) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path (reached_trans _ _ _ _ _ _ At Site) Time _ Floor KeyGap Kind Fetch Call After Before
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(orders_memory msg tx x en eq_refl Orders)
(readable_same bs tx msg fence first x en Eq Read)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
SP (ex_intro _ stop(conj _ (conj Al Lim))) Seed EndBuf Low ltac:(lia) Ia).
- destruct Funding as(cut & pre & A & B & C & L & E & Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
- change(heap_ptr_at(state_frame u)stop);rewrite <-End;exact H.
Qed.
End QcX0.

Module QcX1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Q2U Qj2 Qjw Qaxp Qc1 Qago Qcc8 Qafi Qh4 QfE QY QT Qah Qav QdM Qaq Qbg QaV QaK Qak Qbb Qq1 QaE QKm Qcb Qbr Qa4 QQ QcP Qa6 Qab Qai Qbz Qdc QeM Qex QNq Qaf Qan QxN QJ Qc9 Qaa QN Qha QG Qaz Qbv.
Import Qas QccV Qaus QrK Qabj.
Import QcXW QTN QaQ QaUS Qaq1 Q6F Qcg QaE2.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

 
Theorem transfer_switch_band root region origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys prologue en ->
storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/created_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx anchor fence first recipient) ->
log_packet_head origin bs pl rows n bo arr tx log buf address anchor fence first lo ->
(exists e,active_child origin e) -> outer_seed en bs root ->88<=w2n bs ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning en bs tx anchor fence first(band_owns region bs buf) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
band_frame en t bs root log buf.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR Logs Act Outer BaseBS AboveBuf EndBuf Rt.
pose proof(reached_trans _ _ _ _ _ _ Sys ProSite)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.QxN.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qj2.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.Qaxp.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(prologue_transfer_addresses en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(scalar_frame_access en ev 112 Me Fr ltac:(lia) eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(quiet_call_finishes_as_return s t (strlit "move_ether") args move ls rt outcome (proj1 Ms)
ltac:(vm_compute;reflexivity) Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(indexed_transfer_tables_same_data en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit) Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(transfer_data en m block tx anchor fence first Same Dom (reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,separated_block_account_key block key \/created_key en block tx anchor fence first key ->
separated_block_account_key block key \/created_key m block tx anchor fence first key).
{ intros key [K|K];[now left|right;exact(created_key_keep en m _ _ _ _ _ _ Preserve K)]. }

assert(Mem:memory m=memory en)by exact(f_equal fst Same).
assert(Seed:outer_seed m block root)by(unfold outer_seed,root_known_empty in *;unfold gas_cell in *;now rewrite Mem).
intros a InBand.
rewrite <- (f_equal (fun d=>d a) Mem : memory m a=memory en a).
refine(proj2(transfer_protected input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient root region
D Sys (reached_trans _ _ _ _ _ _ ProSite Move) Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient
(Lift _ SR) (Lift _ RR) Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0) Logs Act Seed BaseBS AboveBuf EndBuf (Preserve _ Rt)) a InBand).
apply(layout_move origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
Qed.
End QcX1.

Module Qdvl.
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
Import QYQ Q2V Qahh Q8L Qay3 Qc1 Qago Qcc9 QY QT Qaq QaK Qak Qa4 QQ Qab Qai Qex Qan QJ Qc9 Qac Qag Qqk Qaa QN Qha QG Qlm.
Import QbSd QrK Qabj Qas.
Import QTN QaQ QaUS Qaq1 Q6F Qcg QaE2 QcX1 QaE.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma paid_move_band root region sys input ctxt s0 k lower (en entry p:S) child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->
memory_globals en=memory_globals pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached begin_generic en(function_body guestFn_frame_start)entry ->
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->readable_paid_keys pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word cm ->
reached(function_body guestFn_frame_start)entry prologue p ->state_frame p=state_frame entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists e,active_child origin e) -> outer_seed p bs root ->88<=w2n bs ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning p bs tx msg fence first(band_owns region bs buf) ->
forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
band_frame p t bs root log buf.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time Logs Act Outer BaseBS AboveBuf EndBuf Rt.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(readable_paid_entry_tables pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root) Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.

destruct Seed as(Tp & R & K & Links).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(transfer_switch_band root region origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main (reached_trans _ _ _ _ _ _ At Pro)) Layout Old Whole Time ltac:(unfold active_child;rewrite G;exact Ev) Fr (eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C) Logs Act Outer BaseBS AboveBuf EndBuf Rt site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End Qdvl.

Module QcX2.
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
Import Qa0D QaJy Qago.
Import Qaus.



Import QiL.
Import QYQ QaEr Qahh QfE QY QT Qah QHp Qbb Qq1 QQ QJ Qag Qqk Qqy QN Qha Qlm Qad QaS.
Import Qab Qak Qas QaL5 QaL6 Qc1 Qaq Qa4 Qai Qex Qac Qan Qaa QG Qbg QaK.
Import Q8L QaAN QaxM Qor QaW Qxu Qt6 Qbk QZ.
Import QaIQ Qel Qr4 QUg QoT QS8 Qrc Qpr Qaf QdM QeM QeT Qc8 Qbt.
Import QaZf QKw Qjv QcC Qcv Qav Qe6 Qdc Qql Qae.
Import Q6l QIc QaLl QbiZ Qabj QrK Qcx QhY QaE QHc Qap.
Import QaWw.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.

Context (a:word 64).
Hypothesis Range:w2n bs<=w2n a /\ w2n a+8<=w2n tx.
Local Abbreviation Step:=(fun x:S=>memory x a=memory pre a).
Local Abbreviation Both:=(fun x:S=>Ready x /\Step x).
Lemma paid_dispatch_protected (Low:sourceBase<=w2n bs) input ctxt s0 k (p:S) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->active_child p child ->frame_record child ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p (fun u=>Ready u /\Step u) site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr site args Here x b ls rt r y At (Init & Old) Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qc8.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
split.
- exact(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x precompile_dispatch ls rt r y At Init Enter Run Flow).
- transitivity(memory x a);[|exact Old].
exact(paid_dispatch_word input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim (proj1 Range) ltac:(lia) Run Flow).
Qed.
Lemma paid_emit_protected input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
Ready x ->Step x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Old Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
transitivity(memory x a);[|exact Old].
refine(emitter_older_word input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim ltac:(lia) _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap)) _)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(LogSpan:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite frame_slot_offset by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
Lemma paid_protected_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B (Init & Old);split.
- exact(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- now rewrite (f_equal fst E:memory y=memory x).
Qed.

Lemma paid_prologue_protected input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Both t) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof prologue_effect_shared as Check.
refine(checked_effects_sound prologue p Both paid_protected_data prologue_mutates _ Mp _ Check p r z (reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:fresh_logs_above x child floor).
{ apply(fresh_log_fields_memory_frame p x child floor Fr Fresh).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At (ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u args0 bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u args0 bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ (proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(quiet_call_finishes_as_return x y (strlit "emit_transfer_log") args b ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qc8.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x (set_locals ls(dec_clock x)) eq_refl (proj1 Prev))as TablesX.
split.
+ exact(paid_emit_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F TablesX Body).
+ exact(paid_emit_protected input ctxt s0 k (set_locals ls(dec_clock x)) y child floor rv D M
(reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F TablesX (proj2 Prev) Body).
Qed.
End Prologue.
End QcX2.

Module Qdvm.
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
Import Qik Qcx QYQ QhY QbXP QbXQ Q8L QbXR QbEd Qa0C Qay3 QazF Qb4U Qaq0 Qago QaDW QY QT Qah Qor Qap QZ Qbg QaK Qak QbS QQ Qab Qai QJ QaY Qc9 Qac Qag Qaa QN Qha QG Qlm.
Import QaCw QbIF QbIG Qcda QbIH QbiZ QrK Qabj Qaus Qas QaE Qad Qae.
Import Qdvl QcX2 QaZm QOU QamY QsB QfD Qaq QTN QaUS Qaq1 Q6F QaE2 Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma paid_child_band head region tab sys input ctxt s0 k lower (en t:S) rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys pre en bs tx msg fence first ->paid_layout_entry en t rec ->
memaddrs t=memaddrs en ->be t=be en ->
log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists e,active_child origin e) -> outer_seed head bs tab ->88<=w2n bs ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
band_state head bs tx msg fence first region tab log buf pre ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows Opened Dt Bt Logs Act Outer BaseBS AboveBuf EndBuf KeyGap (Rt & Old).
split.
{ exact(proj1(launch_paid_child pre bs pl rows n bo arr tx log builder msg fence first (fun _ _=>False) input ctxt s0 k lower en t rec
D U P (reached_trans _ _ _ _ _ _ Sys Main) Data Dom Byte Time Low T J Rows Opened Dt Bt _ Rt)). }
destruct Opened as(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & Globals).
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).

pose proof(band_outer _ _ _ _ _ _ Outer Old)as SeedPre.
pose proof SeedPre as(_ & _ & Bt0 & Tk).
pose proof(proj1 T)as(h0 & _ & _ & _ & _ & _ & Lim0 & _ & TF & FM & Top & FH & _).
change(w2n h0<=scratchStart)in Lim0.
intros a0 Inside.
assert(Span:w2n bs<=w2n a0 /\w2n a0+8<=w2n tx).
{ destruct Inside as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
assert(Away:handler_outside child cr a0).
{ pose proof(proj2 Fr)as(Roof & _).
change scratchEnd with 2965299200 in Roof.
split;[intros i I|];intro Eq;subst a0.
- cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;
rewrite frame_slot_offset in Span by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset in Span by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite (f_equal fst End:memory t=memory final).
transitivity(memory entry a0).
2:{ rewrite Older by lia;rewrite(f_equal fst Data:memory en=memory pre);exact(Old a0 Inside). }
refine(proj2(startup_protected_cell entry final child cr a0 out Mi Empty Ev Cur Fr Gap Away _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(reached_return_time _ _ _ _ Pro))as TimeP.
destruct(readable_paid_prologue_tables pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).

assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & _).
assert(H:heap_ptr_at entry hp).
{ unfold heap_ptr_at;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(world_step origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al
(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte) _ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
assert(PriorMem:forall a,protected_band bs tab log buf a ->memory p a=memory pre a).
{ intros a I;rewrite(f_equal memory E:memory p=memory entry),Older,(f_equal fst Data:memory en=memory pre);[reflexivity|].
destruct I as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
pose proof(paid_move_band pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first tab region sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Logs Act (band_outer _ _ _ _ _ _ SeedPre PriorMem)
BaseBS AboveBuf EndBuf (proj1(proj2 Seed) _ Rt))as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
transitivity(memory pre a0);[|symmetry;exact(PriorMem a0 Inside)].
refine(proj2(paid_prologue_protected pre bs pl rows n bo arr tx log buf msg fence first a0 Span input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ (conj Seed (PriorMem a0 Inside)) Body Flow TimeP _
(paid_dispatch_protected pre bs pl rows n bo arr tx log buf msg fence first a0 Span Low input ctxt s0 k p child D Visit A Fr))).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
rewrite(Frame site x args body ls rt Seen Here Enter v y Call Good a0 Inside);exact(PriorMem a0 Inside).
Qed.
End Prologue.
End Qdvm.

Module Qdvn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QaAO Qbtv QcXU QaE2 QbAK QamY QKV Qjw Q6F QRO QQs Qak4 Q89 Qaq1 QavA Qbe1 QiY Qade Q46 QrK QE7 Qas QCJ QT QU Qkz Qap QZ Qaq Qbu QaK Qjf Qak QaE Qi5 Qlo Qku QQ Qa6 QJI Qab Qai Qan QJ QaY Qac Qaa QN QG Qaz Qao Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem paid_account_band head region tab input ctxt s0 k sys h op ev rec a lower kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->active_child h ev ->state_frame h=state_frame s ->
guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->Live ev rec a x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
pose proof Layout as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block s ws bs item (proj1 Cx) Placed)as(Low & End).
intros Seed KeyGap LogBuf EndBuf Old.
destruct(band_state_frame head x (set_locals ls(dec_clock x)) bs tx msg fence first region tab log buf eq_refl Old)as(Own0 & Pre).
pose proof(band_outer _ _ _ _ _ _ Seed Pre)as Sy.
destruct Names as[->| ->].
- destruct(readable_argument bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At (Sender eq_refl) Here Enter
(located_readable_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.

pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:lookup_key en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
destruct(account_band input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr
Own0 Sy KeyGap LogBuf EndBuf)as(Rz & Post).
exact(conj Rz(band_frame_trans head en z bs tab log buf Pre Post)).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(resident_account_band input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr
Own0 Sy KeyGap LogBuf EndBuf)as(Rz & Post).
exact(conj Rz(band_frame_trans head en z bs tab log buf Pre Post)).
- assert(Addr:has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(funds_alive_operand op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga (proj1 Cell) Root)
site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}

destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(alive_protected input ctxt s0 k sys en z val lower bs pl rows n bo arr tx log buf msg fence first (ev+n2w 240)%w head region tab
D Sys Path U P Time Floor Before After Seed KeyGap LogBuf EndBuf (proj1(proj1 Ix)) (proj1 Ix) Addr KeyArg (conj Own0 Pre) Run).
Qed.
End Loss.
End Qdvn.

Module Qdvo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbIX QcDA QcDz Qcpi Qdvn Qbtw QamY QKV QUZ Q7v Q6F Q9L QQs Qak4 QaLj QbkY Q89 QaWt Qatd QaJw QbIt QiY QUC QaDU Q5O Qaur QaTO Q46 QaoB QrK Qas QCJ QY QT Qkz QYD QRm Qdm Qap Qaq Qb5 Qbu QaK Qjf Qcq Qak QaE Qlo QbC Qs5 Qef Qku QGn QQ Qa6 QeT QjA Qab Qai Qan QJ QaY Qac Qag Qaa QN QG Qaz QwA Qao Qajw Qay Qa8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma funds_lookup_band head region tab buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intros Outer LogBuf EndBuf Old.
exact(lookup_code_band input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After Outer LogBuf EndBuf
(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Old)
RM C Idx Order Addr Mode Run).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma paid_prefix_protected head region tab input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached QG.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
outer_seed head bs tab ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\
band_state head bs tx msg fence first region tab log buf pre.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target Outer B128 LogBuf EndBuf StartBand.
pose proof(proj2 Order)as OrderBand.
pose proof KeyGap as BandGap.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(paid_sites_at s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init (proj1 Seed) Fr Stack)as Price.

set(LayoutAt:=band_state head bs tx msg fence first region tab log buf).
assert(M:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
assert(Ev:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(readable_paid_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec (ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,setup_plain x z ev ->(Links ev x /\Tables x /\target_cells s x ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x z ev msg Saved(target_plain x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa8.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(band_refund head x z bs tx msg fence first region tab log buf Outer OrderBand EndBuf (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(paid_record_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(launch_expand_band head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first (proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Outer OrderBand EndBuf Lx0). }
2:{ exact(record_trans s x z rec Rx (record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply member_name_in in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(before_mark funds_mark(function_body f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
split.
+ exact(proj1(funds_record_lookup input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Floor Order Fr Gap St Ix Here' Path Enter' Body' Key)).
+ intros Ry;exact(funds_lookup_band head region tab buf input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log msg fence first
D Sys Handler U P Time Floor Order Before KeyGap After Gap St Ix Here' Path Enter' Body' Key Outer LogBuf EndBuf Ry). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
exact(paid_account_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Outer KeyGap LogBuf EndBuf Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+ assert(Key:setup_key (set_locals ls(dec_clock x)) ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ refine(funds_other_warm op h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(funds_masked_argument op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init) site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj (fun _=>Cold) _)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga)) Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(launch_warm_call_band head region tab x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga (proj1(proj2 Wa)) Lx Enter Body Good Key Outer BandGap B128 Lx0). }
2:{ exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark funds_mark(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E Dom B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(band_operand head u y bs tx msg fence first region tab log buf Outer OrderBand EndBuf _ Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(launch_fresh_band head region tab log buf u y bs tx msg fence first Outer OrderBand EndBuf Fresh Su)].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(Pass (band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H StartBand)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qdvo.

Module Qdvp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qdvo Qbtw QamY QKV QbiU Qbqj Qawj Q7v Q6F QaqX QQs Qb5q Q89 QiY QUC QaxN QrK QaXM Qas QCJ QT Qh3 Qdm Qap Qaq Qbu QaK Qjf Qcq QRx QaE Qa4 QbC Qku QaL QQ Qa6 Qai Qer QJ QaY Qac Qag Qaa QN QG Qaz Qlm Qay Qa8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma paid_band_exit head region tab input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(op=241 \/op=242) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qdm.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
outer_seed head bs tab ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
let W:=band_state head bs tx msg fence first region tab log buf in
W s ->
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->W mid) ->
W t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout Outer B128 LogBuf EndBuf W StartBand Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(paid_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Write:forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->W pre).
{ intros pre result Run Fl.
exact(proj2(proj2(paid_prefix_protected s bs pl rows n bo arr tx log buf address msg fence first lo
head region tab input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target Outer B128 LogBuf EndBuf StartBand))). }
assert(Reject:forall pre,Live ev rec (ev+n2w 112)%w pre ->W pre ->rejection_tail pre t ev ->
W t /\driver_stack_placed t).
{ intros pre ((Watch & _) & _) L Tail.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(band_refund head pre t bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf Path L)|].
exists ev,rec;auto. }

assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(funds_run h t f0 r ev (fun _=>True) Kind Shape Exec (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L).
destruct(Reject t LiveP (Write t _ Early eq_refl)(rejection_tail_same t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(rejection_tail pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP (Write pre None Run I) Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(function_body f0)h begin_generic en ->guest_arenas en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys A) _).
pose proof(reached_return_time _ _ _ _ A)as T.
destruct(evaluate(begin_generic,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(funds_success f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
split;[|rewrite Eq;intros;discriminate].
exact(band_state_frame head mid t bs tx msg fence first region tab log buf Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L (Write pre None Run I))).
Qed.
End Loss.
End Qdvp.

Module Qdvq.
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
Import QkM QaAk QEO QbqF Q9s QhU QaoS Qawj QbqG Qahj Qs3 Qbqi Qvb Qbk4 QQs Qak4 QcoP Q89 QbiT QavA QawF QWX QbMZ Qbe1 QaB2 Q1e QaGA QLQ QE7 Qdm QpJ QaT Qdl Qjf Qtm Qp9 QbC Qku QaR QbO Qaz Qay.
Import QTN.
Import Qcdb.
Import Qaxr QaL7.
Import Qik Qcx QYQ QhY QbXP QbXQ Q8L QbXR QbEd Qa0C Qay3 QazF Qb4U Qaq0 Qago QaDW QY QT Qah Qor Qap QZ Qbg QaK Qak QbS QQ Qab Qai QJ QaY Qc9 Qac Qag Qaa QN Qha QG Qlm.
Import QaCw QbIF QbIG Qcda QbIH QbiZ QrK Qabj Qaus Qas QaE Qad Qae.
Import QcWp QbgW QOU.
Import QaZm.
Import Qdvm Qdvp QamY Q6F Qcph QcWo.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem paid_dispatch_band anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=241 \/op=242) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
outer_seed anchor bs tab ->88<=w2n bs ->128<=w2n buf ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf s ->
band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (Target0 & Marks & _)
Layout Good SP Outer BaseBS B128 AboveBuf EndBuf StartBand.
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_band_dispatch s t anchor region tab op bs tx log buf msg fence first
Ms Outer (proj2 Order) EndBuf ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(paid_band_exit s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X) Layout Init Seed Target Outer B128 ltac:(lia) EndBuf StartBand _).
intros pre u en mid value Exec (target & PaidPath) Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Held.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact E).
assert(Flow:launch_flow (@None (result 64)))by exact Logic.I.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(no_paid_alive s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(readable_sender s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(reduce_paid_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(paid_accounts_only s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(reduce_paid_price s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(paid_loss s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }

destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & MarkPre) & Msg & High) & _).
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ AtEn))as Clock.
assert(Aen:guest_arenas en).
{ refine(generic_arenas input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:memory_globals en=memory_globals pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(executing_stack_data pre en ev rec Same Stack)as St.
pose proof(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 X)))))as Log.

assert(PreChain:current_chain pre ev rec tail).
{ exact(conj (proj1(proj1 Stack))(conj (proj1(proj2(proj1 Stack)))
(upper_spill s pre ev rec tail root stack Chain N Up))). }
pose proof LayoutPre as(ws & item & labels & Work & PW & Placed & Loc & Prefix & Gap0 & Regions).
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions (proj1 IxPre) OrderPre MarkPre)as(Tables & Journal).
pose proof(located_readable_current_key s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target (conj Msg High) Pres)as Input.
assert(Rows:readable_launch_rows en).
{ refine(handler_readable_launch_rows _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(readable_input_rows h pre u ev (opcode_decl op) target bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(readable_paid_opening pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(paid_keys_from_path h pre u en ev (opcode_decl op) target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.

pose proof(paid_layout_opening pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(proj1 Prefix)as PreCache.
destruct(cache_slot_below_block pre ws bs item PreCache Placed)as(Bottom & Ceiling).
pose proof(live_cache_same pre en ws item PreCache Same De Be)as(hp1 & _ & _ & _ & BaseWs & Name & _).
assert(BaseLow:sourceBase<=w2n bs)by lia.
refine(paid_child_band pre bs pl rows n bo arr tx log s buf address lo kb msg fence first anchor region tab sys input ctxt s0 k lower en mid rec
D U P Root AtEn Before After SP Layout _ Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt Good (ex_intro _ ev E) Outer BaseBS AboveBuf EndBuf KeyGap Held).
destruct(paid_packet s bs pl rows n bo arr tx log buf address msg fence first lo
(fun _ _=>False) input ctxt s0 k sys lower h pre op None ev rec kb D Root Hit U P Time Floor Order KeyGap Op H Exec Flow Before After Buf Arena Fr Sep (proj1 X) Layout Init Safe Seed Target)
as(((_ & ((Data1 & _) & _)) & _) & _ & _).
intros ws0 item0 L0 _ _ Rows0 Cache;exact(conj(proj1 Data1 L0 Rows0)(proj2 Data1 ws0 item0 kb Cache)).
Qed.
End Qdvq.

Module QcX3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbiS QlA Qbqd Qcx QFM Q1J QKV Qabj QbiX QaoS QaB0 QhY QbbB QTN Q7v QqJ QQg QasX QzI Qamj Qbs2 Qa5P Qbk9 QWX QbnM Qbtd QaXR Qbla QbgL Qbe5 Qavx QbgM Qbk8 Qagn QbiV QbnL QbkX Qbql QrK Q1g QaJ7 Qbqs Qgu Qas QY QT Qav QMy QfD QhB QiD Qiy Qap QdR QaT QZ Qbf QcY QaK Qak Qtm QaE Qp9 Qlo QqL QQ QbO Qpg Qab Qai QJ Qac Qaa QN QG Qaz Qgo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Import QaO QcDy QamY Q6F QbAL.
Import ListNotations.
Import QaAk QaO8 QaoS Qawj QbgW QaL7 QhY QbiR Qahj QOU QbeY Qa9P QbEc QcdY QWX QaB2 Q46 Qbs8 QrK QaGA QcdZ QbAp Qas QY QT Qdm Qap QaT Qbg Qdl QaK Qjf Qtm QaE Qp9 QbC QQ QaR QbO Qab QsZ Qai QJ QaY Qac QmK Qaa QN QG Qaz Qad Qae.
Import Qcd0.
Import QcXZ Qaxr.
Import alignment.
Import Qdvq QaB0 QTN.
Theorem band_without_paid input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
head_orders msg tx x ->w2n sponge_frontier<=w2n pl ->
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->88<=w2n bs ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
128<=w2n buf ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_pending [241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding Good BaseBS Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|[E|Bad]];[apply Ne;auto|apply Ne;auto|exact(Other Bad)]. }
assert(Eq:state_frame en=state_frame x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(path_clock_bound _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(paid_dispatch_band head region tab (w2n op) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path (reached_trans _ _ _ _ _ _ At Site) Time _ Floor KeyGap Kind Fetch Call After Before
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(orders_memory msg tx x en eq_refl Orders)
(readable_same bs tx msg fence first x en Eq Read)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)
SP Seed BaseBS Low LogBuf EndBuf Ia).
- destruct Funding as(cut & pre & A & B & C & L & E & Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
Qed.
End QcX3.

Module Qdvr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QKV QYc Qjw QRO QQs Qak4 Q89 Qbdc QavA QiY QaZg Qago Qaur Q46 QrK Qas QY QT QU Qkz Qap Qaq Qak QaE Qi5 QPS QQ Qa6 QJI Qab Qai Qan QJ QaY Qc9 Qac Qaa QN QG Qao.
Import Qa8s QbNl QOU.
Import QamY Q6F Qbtw Qaz.
Import QbAK Qbtv QaE2 Qaq1.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem create_account_band head region tab ws input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->state_frame h=state_frame s ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
forall site args x p ls rt val z,calls_here site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->gas_cell x ev 112=gas_cell s ev 112 ->
QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work Outer KeyGap LogBuf EndBuf Prior.
assert(Key:exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\readable_key bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(readable_create_argument h x ev bs tx msg fence first site args p ls rt Mh (proj1(proj1(proj1 Cell))) At Here Enter _ _).
2:{ unfold gas_cell;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(located_readable_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Prior)as(Rg & Old).
pose proof(band_outer _ _ _ _ _ _ Outer Old)as Seed.
enough(Held:band_state en bs tx msg fence first region tab log buf z)
by exact(conj(proj1 Held)(band_frame_trans _ _ _ _ _ _ _ Old (proj2 Held))).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:lookup_key en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(account_band input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_account_band input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
Qed.
End Loss.
End Qdvr.

Module Qdvs.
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
Import QKV QaPb QbkZ QLr Qvb Q9L QQs Q89 Qa7b QaqZ QUC Q46 QrK Qas QnR Qap Qaq Qcq QaE QQ QN Qay Qae.
Import QbDX QOU Qam Qad.
Import QamY Q6F Qbtw Qaz.
Import Qaq1 QZ.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context (ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n sponge_frontier<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+journal_bytes<=w2n tx).
Context (start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Local Abbreviation Has:=(fun x=>band_state head bs tx msg fence first region tab log buf x).

Theorem creation_buffers_band h early second:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
mapped h ->output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
pair_rule (creation_cut early second) h (fun x=>
((copy_watch s x bs tx msg fence first ev rec watch /\
Has x /\setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
paid_tables bs pl rows n bo arr tx log buf msg fence first x /\target_cells s x ev msg) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words s x rec).
Proof.
intros Seed KeyGap EndBuf M Steps;apply(pair_from_output _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit (((W & Lx & Rest) & Bg) & Rx) H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp (heap_next hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill (cut_discard_origin early second _ _ _ _ Visit) I H Max (Room _) Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(heap_fold x hp q H Q)as ->;exact Bound. }
destruct(fresh_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
refine(conj(conj(conj Wz(conj _ RestZ))BgZ)Rz).
pose proof(proj1(fresh_paid s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out (proj1 I)))as Res.
destruct Lx as(R & Old);split;[exact(Res _ R)|].
destruct R as(hp0 & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(heap_fold x hp hp0 H Ptr)as Eq;subst hp0.
pose proof Seed as(_ & _ & G1 & G2).
intros q Iq.
assert(Range:w2n bs<=w2n q /\w2n q+8<=w2n tx).
{ destruct Iq as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Out q ltac:(lia) ltac:(lia));exact(Old q Iq).
Qed.
End Prefix.
End Qdvs.

Module Qdvt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa0B QKV QbnJ Qb4V Qbk0 QYc Qb5i QbD2 QbkZ QhY Qvb Q9L QQs Q89 QaqZ Qbdc QiY QUC QaDU Qayi Q5O Qaur QaTO Q46 QaoB Qbja QrK Q1g QE7 Qas QY QT Qah Qkz Qav QfD Qdm Qap QaT Qaq Qcq Qak QaE Qlo Qavc QbT QPS QbC Qs5 Qef Qku QQ Qa6 QeT Qab Qai Qan QJ Qac Qag Qaa Qij QN QG Qay.
Import QcWq QcWr QaDY Qbe9 QOU.
Import QamY Q6F Qbtw Qaz.
Import Qdvr Qdvs QcDA.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem creation_band_prefix head region tab input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(QaqZ.creation_cut early second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
Live ev rec watch pre /\record_words s pre rec /\
band_state head bs tx msg fence first region tab log buf pre.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target Outer KeyGap LogBuf EndBuf Prior.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.

pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
assert(Out:output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(address_frames_suffice s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor create_address_frame create2_address_frame).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start d frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity) At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(reached_keeps_key _ _ Cs frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(reached_keeps_key _ _ Cp frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as B.
unfold keccak_scratch_layout;rewrite A,B;exact Scratch.
}
pose proof(creation_buffers_band s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls))) Fr Gap Floor Before After start kb Layout head region tab h early second Outer KeyGap EndBuf Mh Out)as Pair.
set(LayoutAt:=fun x=>band_state head bs tx msg fence first region tab log buf x).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,setup_plain x z ev ->(Links ev x /\Tables x /\target_cells s x ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x z ev msg Saved(target_plain x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

set(a:=watch)in *.
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(band_refund head x z bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(checked_pair_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre (reached_root _ _) _ Run Flow).
2:{
split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H Prior)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x /\calls_here q f args).
{ destruct early;[exact(reached_cut_call ca_mark _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(account_message s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0) Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(readable_create_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).

apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
pose proof Layout as(ws & item & items & Work & PW & Placed & Loc & Cx & _).
destruct(cache_slot_below_block s ws bs item (proj1 Cx) Placed)as(Low & End).
exact(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work Outer KeyGap LogBuf EndBuf Lx0). }
subst f.
{ destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(launch_expand_band head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first (proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Outer (proj2 Order) EndBuf Lx0). }
2:{ exact(record_trans s x z rec Rx (record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

Qed.
End Loss.
End Qdvt.

Module Qdvu.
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
Import QYQ Qjw QasZ Qabj Qaus Q2V QbIH QbIG Q8L QbIF QiY Qc1 QrK QbSd Qas QY QT Qd7 Qc8 QdM Qor Qap QZ QaK Qak QaE QbS QQ QcP Qab Qai QPT Qaf QJ Qac Qaa QN Qha QG.
Import QcX1 QcX2 QTN Q6F QaUS QaQ QaE2 Qaq1 QsB QfD Qaq Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma creation_child_band region tab sys input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_frame_start)entry ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists e,active_child origin e) -> outer_seed pre bs tab ->88<=w2n bs ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
runtime_tables_owning pre bs tx msg fence first (band_owns region bs buf) ->
band_frame pre entry bs tab log buf -> band_frame pre final bs tab log buf.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Logs Current SeedPre BaseBS AboveBuf EndBuf KeyGap Rt0 OpenKeep.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
pose proof SeedPre as(_ & _ & Bt0 & Tk).
pose proof(proj1(proj1 Init))as(h0 & _ & _ & _ & _ & _ & Lim0 & _ & TF & FM & Top & FH & _).
change(w2n h0<=scratchStart)in Lim0.
intros a0 Inside.
assert(Span:w2n bs<=w2n a0 /\w2n a0+8<=w2n tx).
{ destruct Inside as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
assert(Away:handler_outside child cr a0).
{ pose proof(proj2 Fr)as(Roof & _).
change scratchEnd with 2965299200 in Roof.
split;[intros i I|];intro Eq;subst a0.
- cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;
rewrite frame_slot_offset in Span by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset in Span by(change(dimword 64)with 18446744073709551616;lia);lia. }
transitivity(memory entry a0).
2:exact(OpenKeep a0 Inside).
refine(proj2(startup_protected_cell entry final child cr a0 out Mi Empty Ev Cur Fr Gap Away _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(created_key_keep entry p _ _ _ _ _ _ (preserve_reservations_frame entry p _ _ _ _ _ E) C)as Key.
pose proof(creation_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
assert(Old:band_frame pre p bs tab log buf).
{ intros q I;rewrite(f_equal memory E:memory p=memory entry);exact(OpenKeep q I). }
pose proof(transfer_switch_band tab region origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main Pro) Layout Initial Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key) Logs Current
(band_outer _ _ _ _ _ _ SeedPre Old) BaseBS AboveBuf EndBuf (proj1(proj2 Seed) _ Rt0))as KeepLayout.
transitivity(memory pre a0);[|symmetry;exact(Old a0 Inside)].
refine(proj2(paid_prologue_protected pre bs pl rows n bo arr tx log buf msg fence first a0 Span input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ (conj Seed (Old a0 Inside)) Body Flow Cut _
(paid_dispatch_protected pre bs pl rows n bo arr tx log buf msg fence first a0 Span Low input ctxt s0 k p child D Visit Act Fr))).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qc8.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:{ rewrite(KeepLayout site s args b ls rt Reach Here Enter outcome t Call Good a0 Inside);exact(Old a0 Inside). }
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qdvu.

Module QcX4.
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
Import QYQ QbM1 QbXS Qave QbSE QaDb Qavf Qbe0 Qaus QhY QTN Qvb QIc QaXQ Qc1 Qago QbiZ QE7 Qah Qi7 Qer Qac Qad Qay.
Import Qjw Qa5N Qbqk QbEm QbAs QbwX QawE Qa1T Qbqr Qabj Q2V Qahj QiY QrK Q1g Qas QY Qhb QT QU Qdm Qap QaT QZ QbM Qaq Qbg Qdl QKU QaE QQ Qa6 QcQ Qab Qai QNC QJ QaY Qag Qaa Qqy QN QpO Qha QG Qaz Qbs.
Import QcWt QxP Qam.
Import QaAn.
Import Qdvu QamY QaE2 Q6F Qaq1 QcoR.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_launch_protected (head:S) (region:word 64->N->Prop) (tab:word 64) (start s:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall (a z last:S) ev rec ca sender sp m v,
reached frame_dispatch_call s open_target z /\evaluate(open_target,z)=(Some(panSem.Return v),last) /\
mapped z /\frame_record ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
empty_word z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\has_word z(strlit "child_mark")sp /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\
gas_cell z m 16=panSem.Word sender /\gas_cell z m 32=panSem.Word ca /\
indexed_transfer_tables z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
readable_key bs tx msg fence first z sender /\created_key z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\executing_stack_state a ev rec /\executing_stack_state z ev rec /\
log_between a ev rec /\gas_cell a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
band_state head bs tx msg fence first region tab log buf z ->
band_state head bs tx msg fence first region tab log buf last.

Theorem creation_launch_band head region tab input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
reached QG.entry_call boot main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
driver_stack_placed s ->
outer_seed head bs tab ->88<=w2n bs ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
creation_launch_protected head region tab boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good Placed Outer BaseBS AboveBuf EndBuf KeyGap.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(reached_return_time _ _ _ _ Dispatch))as Time.
unfold creation_launch_protected.
pose proof(creation_launch_writes input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Dispatch Clock Floor Front Before After Layout Good Placed)as Rel.
intros a z last ev rec ca sender sp m v Data (X & Old).
split;[exact(proj1(proj2(Rel a z last ev rec ca sender sp m v Data) _ X))|].
destruct Placed as(parent & pr & _ & _ & _ & E0 & _).
destruct Data as(Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_start_site frame_dispatch_call s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact Target) Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:switch_heap z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns (preserve_reservations_frame z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold gas_cell;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender (proj1 Sw) Sender). }
assert(Keys:forall key,In key storage_globals ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & BT0x & TF0 & FM0 & Top0 & FH0 & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:destruct_layout_step s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(world_step s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H (Hp hp H) Al
(conj(N.le_refl _)Lim) (eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
assert(Mem:band_frame z entry bs tab log buf).
{ pose proof Outer as(_ & _ & BT0 & TK).
intros q I;apply Lower.
destruct I as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log s buf address lo kb msg fence first region tab sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke Good (ex_intro _ parent E0)
(band_outer _ _ _ _ _ _ Outer Old) BaseBS AboveBuf EndBuf KeyGap X Mem)as Final.
intros q I;rewrite(f_equal fst End:memory last=memory final), (Final q I);exact(Old q I).
Qed.
End QcX4.

Module Qdvv.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qdu QaA Qjw Qc1 QbnK QY QT QU QQ Qac Qag Qam Qha Qar QaJ Qad Qbe QaS Qb2 Qau.
Import Qcei Qa9N Qgo.
Open Scope N_scope.

Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem created_mark_older {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
created_key s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
88<=w2n bs ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(returning_sequence created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply return_zero_state in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h & row & Hp & Cell & Live).
change(heap_ptr_at s hp)in Ptr.
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
assert(Val:table_address stored=table_address row)
by(pose proof(proj2 Slot)as Stored;change(gas_cell s tx 56=Word(table_address stored))in Stored;
change(gas_cell s tx 56=Word(table_address row))in Cell;congruence).
rewrite Val in Slot.
destruct(returning_mark_read s mid 56 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
intros Base.
pose proof(proj1(proj2(proj2 Ready)) created_row _ Member Cell)as Bound.
refine(warm_event_older s mid hp row addr bs tx Map Ptr Hi Live Base ltac:(lia) ltac:(lia) ltac:(lia) _).
right;exists en,fin,value;exact(conj Entry(conj Exit(conj T(conj K(conj V Body))))).
Qed.
End Qdvv.

Module Qdvw.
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
Import QRH QkM Qjw Qasf Qcn3 QaPb QLr Qavy QxP Qc1 QaZg Qago QFl Q1e QT4 Qas QT QU Qap QpJ QaT Qak QHp QSC QaE QQ QcP Qa6 Qab Qai QJ QaY Qc9 Qac Qag Qaa QN Qha QG Qaz Qad.
Import QbAK Qcpg QaE2 QaUS QaQ Qaq1 Q6F QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).

Theorem created_nonce_protected tab region input ctxt initial k sys d (s t:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot main sys ->reached main sys frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->
outer_seed s bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning s bs tx msg fence first(band_owns region bs buf) ->
band_frame s t bs tab log buf.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Site.
pose proof(reached_return_time _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\preserves_reservations s z bs tx msg fence first /\Rows z /\Cache z).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(preserve_reservations_frame s g bs tx msg fence first E)as Pass.
pose proof(created_key_keep s g _ _ _ _ _ _ Pass Key)as K.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P Tg Arg K Floor Get ltac:(lia))as(New & Keep & Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(creation_account_layout input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Sub At) U P Clock Floor Before After Work Arg (proj1(proj2 Tg)) K
(rows_frame_step s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
(cache_frame_eq s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs) Get). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own & Rz & Cz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:preserves_reservations s u bs tx msg fence first)by
(intros X H;exact(proj1(relocation_heap z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Fresh Floor (proj1 Work) Before After Rz Cz)as(Ru & Cu).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(initialized_dispatch_storage_key input ctxt initial k d _ u D Sd (reached_trans _ _ _ _ _ _ Path At))as(base & BG & K).
pose proof(proj1 New)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
rewrite B in BG;injection BG as <-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof Ru as(prior & (rn & _ & _ & (ptr & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof New as(R & Index & Ord1 & All).
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Key)as Kg.
destruct(created_key_reads g bs tx msg fence first ca Kg (proj1(proj2 Tg)))as(Tk & Bk).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
assert(Mem:memory g=memory s)by exact(f_equal memory E).
destruct(resident_account_band input ctxt initial k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Visit) U P Get ltac:(lia) (proj1 Tg) Floor ca Tk Bk Arg
(preserve_reservations_frame s g _ _ _ _ _ E _ Rt)
(band_outer s g bs tab log buf Outer ltac:(intros q Iq;now rewrite Mem)) High ltac:(lia) EndBuf)as(_ & Band).
destruct Live as(p & _ & _ & _ & Hp & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Fresh)as Hp0.
unfold heap_ptr_at in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as <-.
assert(Init:band_frame s u bs tab log buf).
{ intros a InBand.
pose proof Outer as(_ & _ & G1 & G2).
assert(Bounds:w2n bs<=w2n a /\w2n a+8<=w2n tx).
{ destruct InBand as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Fresh a ltac:(pose proof(proj1 Work);lia) ltac:(lia)),(Band a InBand),Mem;reflexivity. }
pose proof(commit_protected bs pl rows n bo arr tx log buf address msg fence first lo boot u last v ca L ws item kb tab
M0 (reached_trans _ _ _ _ _ _ Site At) Base Span Gap Order High After New K Ru Cu A
(or_intror(created_key_keep s u _ _ _ _ _ _ Pass Key)) Body (band_outer _ _ _ _ _ _ Outer Init)
ltac:(lia) AboveBuf EndBuf)as Last.
intros q Iq;rewrite(f_equal memory End:memory t=memory last),(Last q Iq);exact(Init q Iq).
Qed.
End Qdvw.

Module Qdvx.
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
Import QRH QkM QcUp Qjw QatB QbSb QUj Qcn7 Qb4N Qa1T QaXQ QaDa Qago QFl Q1e QrK Q5n Qas QT Qap QpJ QaT Qak QSC QaE QQ Qa6 Qab Qai QJ Qc9 Qac Qaa QN Qha QG Qaz.
Import Qc1 Qdvv Qdvw Qcpg QaE2 QaUS QaQ Qaq1 Q6F QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem trace_storage_protected tab region input ctxt initial k sys d (s z:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Tables s ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->creation_trace s ca z ->
outer_seed s bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning s bs tx msg fence first(band_owns region bs buf) ->
band_frame s z bs tab log buf.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs
(a & b & c & v & e & f & A & (Del & _ & ret & Done) & B & (Mark & Arg & rv & Mk) & E & (Inc & Addr & ri & Run) & F) Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(reached_trans _ _ _ _ _ _ Path Del)as Da.
pose proof(reached_trans _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,state_frame y=state_frame x ->Rows x ->Cache x ->Rows y /\Cache y).
{ intros x y Eq R C;exact(conj(rows_frame_step x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R)
(cache_frame_eq x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra & Ca).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta & Ka).
destruct(initialized_dispatch_storage_key input ctxt initial k d _ a D Sd Da)as(base & BG & K).
pose proof(proj1 Ta)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in BG;injection BG as <-.
destruct(clear_layout bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb & Cb).
destruct(creation_destroy input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb & Kb & Transfer & _).
destruct(Frame b c B Rb Cb)as(Rc & Cc).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kc).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd(reached_trans _ _ _ _ _ _ Path Mark)))as Mc.
destruct(mark_created_layout c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv
Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv & Cv).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv & Pass & _).
destruct(Frame v e E Rv Cv)as(Re & Ce).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first v e ca E Tv
(created_key_keep c v _ _ _ _ _ _ Pass Kc))as(Te & Ke).
pose proof(reached_trans _ _ _ _ _ _ Path Inc)as De.
pose proof(clear_protected bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb tab
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done
(band_outer s a bs tab log buf Outer ltac:(intros q I;now rewrite(f_equal memory A:memory a=memory s))) ltac:(lia) AboveBuf EndBuf)as Clear.
pose proof(created_mark_older c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk ltac:(lia))as Marked.
assert(Init:band_frame s e bs tab log buf).
{ intros q I.
pose proof Outer as(_ & _ & G1 & G2).
assert(Bounds:w2n bs<=w2n q /\w2n q+8<=w2n tx).
{ destruct I as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
rewrite(f_equal memory E:memory e=memory v),(Marked q (proj1 Bounds)(proj2 Bounds)),
(f_equal memory B:memory c=memory b),(Clear q I),(f_equal memory A:memory a=memory s);reflexivity. }
pose proof(created_nonce_protected tab region input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock (path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De)) Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run
(band_outer _ _ _ _ _ _ Outer Init) AboveBuf EndBuf
(preserve_reservations_frame v e _ _ _ _ _ E _ (Pass _ (preserve_reservations_frame b c _ _ _ _ _ B _
(proj1(proj2 Transfer _ (preserve_reservations_frame s a _ _ _ _ _ A _ Rt)))))))as Nonce.
intros q I;rewrite(f_equal memory F:memory z=memory f),(Nonce q I);exact(Init q I).
Qed.
End Qdvx.

Module Qdvy.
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
Import QRH Q1I QkM Qjw Qa1T Qcn8 Qabj QhU QhY Qvb QFl Q1e QrK Q1g QE7 Qas QT Qap QpJ QaT Qbg QaE Qa6 Qai QJ Qac QN Qha QG Qaz Qad Qbs.
Import Qdvx QaE2 QaUS QaQ Qaq1 Q6F QZ Qqy.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem guard_storage_band tab region input ctxt initial k sys d (s a en z t:S) ca lower kb m (fp:word 64) root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)en ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
reached root a site en ->globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->state_frame t=state_frame z ->
storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->
outer_seed a bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning a bs tx msg fence first(band_owns region bs buf) ->
band_frame a t bs tab log buf.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Stored as(ws & item & L & Work & PW & Placed & LL & C & Gap & Rows).
pose proof Rows as Ra;pose proof C as Ca.
destruct(cache_slot_below_block a ws bs item(proj1 Ca)Placed)as(Base & Span).
assert(Initial:band_frame a en bs tab log buf).
{ pose proof Outer as(_ & _ & G1 & G2).
pose proof Rt as(h0 & _ & _ & _ & _ & _ & Lim0 & BT & TF & FM & MF & FH & _).
change(w2n h0<=scratchStart)in Lim0.
intros q I;apply Outside.
destruct I as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
pose proof(reached_domain _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(trace_storage_protected tab region input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(storage_layout_frame boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Tables K Floor Order High After Work Base Span Gap _ _ Trace (band_outer _ _ _ _ _ _ Outer Initial) AboveBuf EndBuf
(runtime_tables_heap_frame a en _ _ _ _ _ _ Rt Dom Byte _ _))as Result.
- pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+ constructor;[exact H|unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|
rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+ intros key [<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+ intros key [<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Outside;lia.
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;lia.
- intros q I;rewrite(f_equal memory End:memory t=memory z),(Result q I);exact(Initial q I).
Qed.
End Qdvy.

Module QcX5.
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
Import Qa5N Qbqk QbEm QbAs QbwX QawE Qa1T Qbqr Q2V Q1g Qhb Qbg QKU QNC QaY Qag Qqy QpO Qbs.
Import QcWs QcoR QxP Qaus Qam.
Import Qa4o QbAq QbnZ Qa1S Qbk1 QacC QbwW Qbk2 Qjw QbnY Qa8r QbeZ Qblk QbAr QbEn Qbk3 Qbjb QbqE Qabj Qahj Qadf QbEo Qbdd QiY Qayi QrK Qas QY QT QU Qav QiZ Qdm QnR Qap QaT QZ QbM Qaq Qdl QaK Qjf QaE Qa4 Qavc QbT QbC QQ Qa6 QcQ QbO Qab Qai Qer QJ Qac Qaa QN Qha QG Qaz Qks.
Import QcX4 Qdvy QamY QaE2 Qaq1 Q6F.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_open_band (head:S) (region:word 64->N->Prop) (tab:word 64) (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
creation_exit y r stop o ->reached(creation_body second)h (nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->executing_stack_state after ev rec ->
indexed_transfer_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
has_word after(strlit "sender_address")sender ->readable_key bs tx msg fence first after sender ->
has_word after(strlit "contract_address")ca ->created_key after bs tx msg fence first ca ->
log_between after ev rec ->gas_cell after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,current_chain after ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
Q after ->destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
band_state head bs tx msg fence first region tab log buf after ->
band_state head bs tx msg fence first region tab log buf y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem launch_open_band head region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->outer_seed head bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
creation_launch_protected head region tab start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_open_band head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Outer AboveBuf EndBuf Next. unfold creation_open_band.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step (Rt & Old).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(creation_open_storage a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(creation_trace_run en fin m ca child (proj1 Me) Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(guard_storage input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step)as(Sz & Dz).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
assert(Rel:relocation_step a z bs tx msg fence first).
{ refine(relocation_trans a en z _ _ _ _ _ _
(launch_trace input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor Layout Order Before After Me Te Kc Gm Trace)).
intros X R;split.
- refine(runtime_tables_heap_frame a en bs tx msg fence first X R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
+ intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+ intros q Small;apply Outside;left;lia.
- intros ptr0 len I _ q C0.
destruct R as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit ptr0 len I)as(_ & _ & Top0).
change(w2n hp<=scratchStart)in Lim;apply Outside;left;unfold contained_word in C0;lia. }
pose proof(guard_storage_band tab region input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step
(band_outer _ _ _ _ _ _ Outer Old) AboveBuf EndBuf Rt)as TraceBand.
assert(AtZ:band_state head bs tx msg fence first region tab log buf z)
by exact(conj(proj1(Rel _ Rt))(band_frame_trans _ _ _ _ _ _ _ Old TraceBand)).
destruct(creation_depth en z last m child (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(band_state_frame head z y bs tx msg fence first region tab log buf E AtZ)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(executing_stack_data z y ev rec (f_equal (@memory_globals _) E) Ready))))). }
split;[|intros;destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];congruence].
refine(band_state_frame head last y bs tx msg fence first region tab log buf (eq_trans Back Exit) _).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I Hv;unfold has_word;rewrite(proj2 Loc)by auto;exact Hv. }
refine(Next a z last ev rec ca sender sp m v _ AtZ).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key [<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Contract]|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(readable_key_keep a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End QcX5.

Module Qdvz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QlA QKV Qjw Q2V QLr QbDX QhY Q7v Qavy Qvb QRO QQs Qak4 QiY Qc1 Qa29 QaZg Qbk7 Qago QrK QE7 Qas QT QU Qdm Qap Qaq Qak QaE Qi5 QQ Qa6 QJI Qai QJ QaY Qac Qag Qaa QaQ QN QpO QG Qad Qa8.
Import Qa8s QbNl QOU Qam.
Import QbAK Qbtv QamY QaE2 Qaq1 Q6F Qaz QZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem sender_nonce_read head region tab input ctxt s0 k sys lower kb ev rec (x t:S) rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=function_body guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
mapped x ->has_word x(strlit "addr")addr ->readable_key bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
exists u last v,
reached nonce x(function_body guestFn_modify_state_commit)u /\has_word u(strlit "addr")addr /\
readable_key bs tx msg fence first u addr /\Live ev rec a u /\band_state head bs tx msg fence first region tab log buf u /\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L (owns & R & Own) Run Outer KeyGap LogBuf EndBuf Prior.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa8.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(function_body guestFn_get_account)g ->
state_frame g=state_frame x ->has_word g(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\preserves_regions g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Key.
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Get)as(_ & Lz & High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg & St & _) & (_ & aa & ak & Linked) & (Ix & Fields & _) & _) & _).
destruct(created_key_reads g bs tx msg fence first addr Key (proj2(proj2(proj1 Ix))))as(Tk & Bk).
destruct(executing_scratch_ptr g ev rec St)as(sp & Sp & Low & Cap).
destruct(resident_setter_post input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia) Get)as(_ & _ & _ & _ & Preserve & _).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(paid_getter input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(key_facts_of_lookup g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(account_region_frame input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Get ltac:(lia) St RM Floor addr Kp Kb Addr). }
unshelve epose proof(nonce_to_commit x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(fresh_paid s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(owning_state_frame x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:readable_key bs tx msg fence first u addr).
{ apply(readable_key_keep z u _ _ _ _ _ addr Keep).
apply(readable_key_regions bs tx msg fence first g z addr Preserve).
exact(readable_key_keep x g _ _ _ _ _ addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode). }
assert(HeldU:band_state head bs tx msg fence first region tab log buf u).
{ destruct(band_state_frame head x g bs tx msg fence first region tab log buf E Prior)as(Rg & Old).
pose proof(band_outer _ _ _ _ _ _ Outer Old)as Seed.
enough(Ok:band_state g bs tx msg fence first region tab log buf z).
{ destruct Ok as(Rz0 & Band);split;[exact(Keep _ Rz0)|].
destruct Rz0 as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold heap_ptr_at in H,Ptr0;rewrite H in Ptr0;injection Ptr0 as <-.
pose proof Outer as(_ & _ & G1 & G2).
intros q Iq.
assert(Range:w2n bs<=w2n q /\w2n q+8<=w2n tx).
{ destruct Iq as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Out q ltac:(pose proof(proj1 Order);lia) ltac:(lia)),(Band q Iq);exact(Old q Iq). }
pose proof Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(account_band input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Get (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor addr Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+ pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Held.
destruct(created_key_reads g bs tx msg fence first addr Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_account_band input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Get (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor addr Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
pose proof Finish as((_ & ((R1 & C1) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia) ltac:(lia)).
rewrite <-(f_equal memory E:memory g=memory x).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
enough(Band:setter_band g z ws bs)by exact(Band q0 ltac:(lia) High0).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get (N.le_trans _ _ _ Time T) Work Floor addr Kp Kb Addr Low Top (proj1(proj1 Ix))).
+ pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Held.
destruct(created_key_reads g bs tx msg fence first addr Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top (proj1(proj1 Ix)) Work Floor Kp Kb Addr Get (N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj HeldU(conj Ready(conj (ex_intro _ more(conj (Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End))))))))).
destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qdvz.

Module QdvA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkM Qjw QatB Qabj QhU QhY Qvb QQs QiY Q1e QrK QT4 QLQ QE7 Qas QT Qyj QU QpJ QaT Qaq QSC QaE QQ Qa6 QJ Qaa QN QG Qaz.
Import Qbbz QbgK QxP.
Import Qcd2 Qcpg QamY QaE2 Qaq1 Q6F.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem sender_nonce_commit head region tab input ctxt s0 k d kb ev rec (u t:S) v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_modify_state_commit)u ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped u ->has_word u(strlit "addr")addr ->readable_key bs tx msg fence first u addr ->
Live ev rec (ev+n2w 112)%w u ->
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
outer_seed head bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf u ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run Outer AboveBuf EndBuf (Rt & Old).
split.
{ exact(proj1(Qcd2.launch_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run _ Rt)). }
destruct LiveU as(((_ & Stack & _) & ((Rows & Cache) & _) & ((Ix & _) & Fields & Links) & _) & _).
destruct Layout as(ws & item & L & Work & PW & Placed & LL & Cx & Sep & Seed).
destruct Stored as(w & q & items & _ & _ & Pu & _ & Cu & _).
destruct(live_cache_unique u ws item w q (proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(row_transfer_tables u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
pose proof At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
destruct(cache_slot_below_block s ws bs item (proj1 Cx) Placed)as(Base & Span).
refine(band_frame_trans _ _ _ _ _ _ _ Old _).
exact(commit_protected bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr L ws item kb tab
M0 (reached_trans _ _ _ _ _ _ Site Path) Base Span Sep Order High After (conj RM(conj Index(conj Floor All)))
K At (Cache ws item kb Cx) Arg Key Run (band_outer _ _ _ _ _ _ Outer Old) ltac:(lia) AboveBuf EndBuf).
Qed.
End Loss.
End QdvA.

Module QcX6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbk5 QbnZ QaZd QanG Qa8r Qayi.
Import QFM QYQ Q98 Qblk Qabj Qaus Q2V Qadf Qb5k Qb5l QVW QQs QbD5 QiY Qc1 QrK Q1g Qas QY QT QU Qdm Qap QaT QZ Qaq QaE QQ Qa6 Qab Qai QJ Qac Qag Qaa QaQ QN QpO Qha QG Qaz.
Import Qcd1 QOU QaDY QaPc QcCP Qcd2.
Import Qdvz QdvA QamY Q6F.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Definition band_nonce_entry (start:S) kb (post last:S) ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\band_state head bs tx msg fence first region tab log buf en /\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell en ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Definition band_nonce_exit (start:S) kb (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\band_state head bs tx msg fence first region tab log buf after /\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_band_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
outer_seed head bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_nonce_entry start kb post last ev rec ca o ->
exists hit,band_nonce_exit start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack Outer AboveBuf EndBuf
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Res & Stored & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(sender_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run Outer KeyGap ltac:(lia) EndBuf Res)
as(u & t & v & At & A & KeyU & Lu & Ry & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
pose proof(sender_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) M0 KeyGap Order Before After Layout StoredU
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit Outer AboveBuf EndBuf Ry)as Rel.
destruct(storage_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) M0 KeyGap Order Before After Layout StoredU
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(StoredT & Step).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After Layout
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans (Hi i (proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans (Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(indexed_transfer_tables_same_data t after _ _ _ _ _ _ _ _ _ _ _ _ Data (f_equal memaddrs E)(f_equal be E) Tables)|].
split;[exact(executing_stack_data t after ev rec Data St)|].
split.
{ exact(band_state_frame head t after bs tx msg fence first region tab log buf E Rel). }
split;[exact(storage_layout_frame start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QVW.operand_heap(state_frame t)(state_frame after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End QcX6.

Module QdvB.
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
Import Qdu QaOe QaY5 Qbbq QaH3 Qb7 Qas QY QT QU Qj3 QaD QQ QJ Qac Qpa QaH QaQ QN Qam Qar QEx QaJ Qad Qb2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.


Import QkH Qdu Qaw QaA QaUS Q6F Qaq1 Qim Qb7 Qas QY QT QQQ QU Qcg Qap QZ Qak QLv Qgn QGZ QQ QcP Qaaf Qtl Qp3 QGz Qxu QTk QJI QNF Qab Qai Qhy QJ Qg2 Qac QfO Qaa Qbh QaH QaQ QFw QN Qam QG Qaz Qad Qbk QsN.

Import Qbtv QcDt Qpa.
Import QbAK QamY QaE2.
Theorem deploy_mark_protected {F}(x y:state 64 F) addr val bs pl rows n bo arr tx log builder msg fence first head region outer buf:
mapped x ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at x bs 72 20 addr ->has_word x(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,x)=(Some(panSem.Return val),y) ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->
band_state head bs tx msg fence first region outer log buf x ->
band_state head bs tx msg fence first region outer log buf y.
Proof.
intros M RM Q A Mark Initial Gap L (Rt & Old).
pose proof(band_outer _ _ _ _ _ _ Initial Old)as Seed.
set(owns:=band_owns region bs buf)in *.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning x bs tx msg fence first O)by exact(combine_runtime_regions x bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
assert(Post:runtime_tables_owning y bs tx msg fence first O /\outer_seed y bs outer /\frozen O bs x y).
{
pose proof Q as(hp & row & H & Slot & _).
destruct(returning_block_mark x y bs (table_address row) val (proj1 M) Bs Slot Mark)
as(en & fin & rv & arg & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in A,Input;rewrite A in Input;injection Input as <-.
refine(owner_outer_set outer bs tx msg fence first O BsR TxR MsgR x x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body (conj RO(conj Seed(fun _ _=>eq_refl)))).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[left|exact T].
change(gas_cell(state_frame en)bs 72=Word(table_address row));rewrite Entry;exact(proj2 Slot).
}
destruct Post as(ROz & (_ & Final & _) & Fz).
split;[exact(runtime_subset y bs tx msg fence first owns O ROz (fun b len Own=>or_introl Own))|].
refine(band_frame_trans _ _ _ _ _ _ _ Old _).
pose proof Seed as(Name & Root & Bt & Tk).
intros a [Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(block_key_address bs),(receipt_region_size (block_key_address bs)(band_end buf)).
split;[left;right;auto|unfold contained_word,receipt_region_size;rewrite band_end_exact by lia;lia].
- apply Fz;split;[rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End QdvB.

Module QcX7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QKV Qa5L Q98 Q1W Q7v QQs Qak4 QUC Qbja QrK Q1g Qas QT QU Qm6 Qdm Qaq QaE Qa1 QQ Qab QJ Qac Qag QbE Q2b QaQ QN Qa8.
Import Qb5t QOU QaPc Qbjb.
Import QcDz QamY Q6F Qaz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Theorem creation_warm_band (start x t:S) ev rec ca kb:
let a:=(ev+n2w 112)%w in
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word x(strlit "contract_address")ca ->
warm_relative_key x(load_table(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(warm_call,x)=(None,t) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros a M Fr Gap Cls Before After Key Safe ((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga) Write Layout Outer KeyGap B128 Held.
destruct(creation_site x ev rec 112 Fr Gap (proj1(proj2 Wa)) eq_refl)as(_ & _ & _ & _ & Cell).
unfold warm_call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")warm_args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
assert(Arg:has_word(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[warm_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look]. }
exact(band_state_frame head z (set_locals (locals x)z) bs tx msg fence first region tab log buf eq_refl
(launch_warm_call_band head region tab x z ev rec warm_args p l sh _ bs pl rows n bo arr tx log buf msg fence first
M Fr Ga (proj1(proj2 Wa)) Lx Enter Body I (ex_intro _ ca(conj Arg Safe)) Outer KeyGap B128 Held)).
Qed.
Definition band_warmed_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists u w final,
reached after_sender post gc_rest1 u /\state_frame u=state_frame post /\
evaluate(warm_call,u)=(None,w) /\reached after_sender post after_warm w /\
has_word w(strlit "contract_address")ca /\Live ev rec (ev+n2w 112)%w w /\
(storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf w) /\
record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,runtime_tables_owning w bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_warm,w)=(o,final) /\state_frame last=state_frame final.

Theorem reach_warm_band (start:S) kb (post last:S) ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word post(strlit "contract_address")ca ->warm_relative_key post(load_table(memory post)ev 168)ca ->
Live ev rec (ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24) ->
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->
band_state head bs tx msg fence first region tab log buf post ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->
creation_warming post last o ->band_warmed_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Held Outer KeyGap B128 Warm.
destruct(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u & w & final & At & Eq & Call & Site & Kw & Lw & Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa8.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:has_word u(strlit "contract_address")ca)by(unfold has_word in Kw;rewrite (discard_call_locals _ _ _ _ Call) in Kw;exact Kw).
assert(SafeU:warm_relative_key u(load_table(memory u)ev 168)ca).
{ change(warm_relative_key(state_frame u)(load_table(memory(state_frame u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After (f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)L)as Lu.
pose proof(storage_layout_frame start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
split.
- exact(creation_warm_storage s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0).
- exact(creation_warm_band start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0 Outer KeyGap B128
(band_state_frame head post u bs tx msg fence first region tab log buf Eq Held)).
Qed.
End Loss.
End QcX7.

Module QcX8.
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
Import Qbl QaP2 QaZg Qak QaY Qc9 Qag Qqy.
Import QKV QaNs Q98 Qbjb QhY Q7v Qvb QQs Qak4 Qb4m Qcdc Qago QrK QE7 Qas QT QU Qh3 Qdm Qap Qaq QaE QQ Qa6 QJI Qab Qai QJ Qac Qaa QaQ QN QG Qa8.
Import QbSF QcoS QaPc QOU QaDY Qayi Q5O.
Import QcX7 QcDx QamY Q6F QbIX Qaz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Theorem created_alive_band head region tab ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->Held en ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf en ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work (owns & R & Own) Live Run Outer KeyGap LogBuf EndBuf Prior.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:runtime_tables_owning x bs tx msg fence first owns)
by(exact(runtime_tables_heap_frame en x _ _ _ _ _ _ R eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(address_queries x bs tx msg fence first target (ex_intro _ owns(conj Rx Own)) Al Read)as(Tk & Bk).
pose proof(reached_return_time _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge target (or_intror(conj Tk Bk)) eq_refl (proj1 Ix) Outer KeyGap LogBuf EndBuf
(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Prior))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(band_operand head y _ bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf _ Keep).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal (fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Definition band_alive_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post after_alive v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf v) /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_alive,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_alive_band input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_warmed_run s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
band_alive_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow Outer KeyGap LogBuf EndBuf
(u & w & fin & _ & _ & _ & At & Key & L & (LayoutX & Res) & _ & High & (owns & R & Own) & Run & Exit).
destruct(run_alive w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa8.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(resident_alive input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as((more & Rz & Oz) & Lz & Keep).
exists v,final;refine(conj (reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block w ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique w ws item w0 q (proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:setter_band en z ws bs).
{ exact(resident_alive_band ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read). }
split.
2:{ refine(band_state_frame head z v bs tx msg fence first region tab log buf eq_refl _).
exact(created_alive_band head region tab ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read Outer KeyGap LogBuf EndBuf (band_state_frame head w en bs tx msg fence first region tab log buf eq_refl Res)). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q (N.le_trans _ _ _ (executing_stack_floor s ev rec St) Q))).
- exists more;exact(conj(owning_state_frame z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End QcX8.

Module QcX9.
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
Import QaZd QanG Q98 QbnY Qasz QaRJ QQs Qayi Q5O QrK Qas QY QU Qaq QRx QaE QQ Qgc Qab QJ Qac Qaa QaQ QN.
Import QcoT Qa8r QaDY QOU.
Import QamY Q6F Qbtw Qaz.
Import QcX8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Definition band_deploy_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post deploy_site v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf v) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_site,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_deploy_band start kb post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->

outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_alive_run s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf v) /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\local_refund ev rec v last /\refund_path v last) \/
band_deploy_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Outer Order EndBuf (v & final & At & Key & L & Lv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(gas_cut ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self (fun _ _=>eq_refl) F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(gas_positions post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:local_refund ev rec v final).
{ refine(refund_fields_step ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
split;[|exact(refund_trans v final last (gas_refund_path v final ev Fr (conj G(conj D(conj B W))))(refund_same final last Exit))].
exact(refund_join ev rec v final last Back(refund_equal ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(gas_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(refund_storage start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path v u ev Fr Move) (proj1 Lv))as StoredU.
pose proof(band_refund head v u bs tx msg fence first region tab log buf Outer Order EndBuf (gas_refund_path v u ev Fr Move) (proj2 Lv))as Held.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj (conj StoredU Held)(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End QcX9.

Module QbIY.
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
Import QaP2 QhY Qvb Qa29 QaZg QE7 Qak QaY Qag Qey.
Import QKV QaZd QanG Q98 Qa8r QbAD QbRQ Q7v QQs Qak4 QrK Q1g Qas QY QT QU Qm6 Qdm Qap Qaq QaE QQ Qa6 QJI Qab Qai QJ Qac Qaa QaQ QN QG Qa8.
Import QcoU QbNl QaPc QOU.
Import QamY Q6F Qbtw Qaz.
Import QcX9 QbAK QaE2 Qaq1.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Definition deploy_checks:=match function_body guestFn_account_deployable with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_account_band head region tab input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->
C en ->evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf en ->
exists x last,reached (function_body guestFn_account_deployable) en deploy_checks x /\has_word x(strlit "addr")target /\
Held x /\C x /\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf x) /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\state_frame z=state_frame last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored (owns & R & Own) Live Run Outer KeyGap LogBuf EndBuf Prior.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(resident_account input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys (reached_trans _ _ _ _ _ _ Visit ReadSite) U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Le Get)
as((more & Rm & Om) & Lm & High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(owning_state_frame mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block en ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries e bs tx msg fence first target
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Al (proj2(proj2 Ix)))as(Tk & Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
split.
2:{ destruct(band_state_frame head en e bs tx msg fence first region tab log buf eq_refl Prior)as(Re & Old).
destruct(resident_account_band input ctxt s0 k e mid value lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys At) U P Get (N.le_trans _ _ _ Time T) (proj1 Ix) Sponge target Tk Bk eq_refl Re
(band_outer _ _ _ _ _ _ Outer Old) KeyGap LogBuf EndBuf)as(Rmid & Band).
exact(band_state_frame head mid x bs tx msg fence first region tab log buf eq_refl
(conj Rmid(band_frame_trans _ _ _ _ _ _ _ Old Band))). }
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof Live as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique en ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(resident_getter_band input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top (proj1 Ix) Work Sponge Tk Bk eq_refl Get (N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Definition band_checked_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\has_word x(strlit "addr")ca /\
Live ev rec (ev+n2w 112)%w x /\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf x) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell x ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
state_frame z=state_frame exit /\reached after_sender post gc_t2 z /\
has_word z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_checks_band input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_deploy_run s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
band_checked_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow Outer KeyGap LogBuf EndBuf
(w & fin & At & Key & L & (Stored & Res) & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa8.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(deploy_account_band head region tab input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(Q1g.storage_layout_frame start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read Outer KeyGap LogBuf EndBuf (band_state_frame head w en bs tx msg fence first region tab log buf eq_refl Res))
as(x & exit & SiteX & KeyX & Held & Lx & (Sx & Rx0) & Keep & Rest & Done).
pose proof(conj Sx Rx0)as StoredX.
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(gas_positions w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End QbIY.

Module QcYa.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qaw QkM Qbc8 Qbc9 Qa69 QjK QaY Qpa QaH QpO.
Import QKV QaZd QanG Q98 QaP2 QbqE QbRR QhY Q7v Qvb QQs Qak4 QbRS Qago QrK Qa7a QE7 Qas QY QT QU Qm6 Qdm Qap Qaq QaE QQ QJI Qab Qai QJ Qac Qag Qaa QaQ QN QG Qa8.
Import Qhq QbAF QOU QaPc Qc1 QbSe Qam Qad.
Import QamY Q6F Qbtw Qaz.
Import QdvB QbIY Qaq1 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem root_protected head region tab ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_ws_storage_root_of)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
cache_prefix o ws item kb bs pl rows n bo arr tx log builder msg fence first ->
C en ->evaluate(function_body guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->
preserves_reservations en z bs tx msg fence first ->outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf en ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Source
(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga) Run.
destruct Layout as(w & q & items & Work & _ & Placed & _ & Original & _).
destruct(live_cache_unique o ws item w q (proj1 Source)(proj1 Original))as(-> & ->).
pose proof(cache_slot_below_block o ws bs item (proj1 Original)Placed)as(_ & Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(root_window input ctxt s0 k en z lower ws hp nib sp rec ret D (reached_trans _ _ _ _ _ _ Sys Visit)
U P ltac:(lia) H Al ltac:(lia) Front Now Below Run Low Cap Sp)as(stop & Out).
intros Pass Seed KeyGap EndBuf (Rx & Old);split;[exact(Pass _ Rx)|].
intros q I;rewrite <- (Old q I).
apply(window_low _ _ _ _ _ _ Out);pose proof Seed as(_ & _ & Bt0 & Tk);
destruct I as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Definition band_collision_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\has_word z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec (ev+n2w 112)%w z /\(storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf z) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell z ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_collision_band input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->w2n buf<=w2n tx ->
band_checked_run s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
band_collision_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al Seed KeyGap B128 EndBuf
(x & exit & z & v & final & At & Key & L & (Stored & Res0) & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa8.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q0 & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q0 (proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec (ev+n2w 112)%w).
set(Hold:=fun u:S=>runtime_tables_owning u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\band_state head bs tx msg fence first region tab log buf u /\setter_band x u ws bs /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,state_frame b=state_frame a ->Ok a ->Ok b).
{ intros a b E (I & H & Px & Band & Keep).
refine(conj (paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal (@memory_globals HostMemory.HostMemory)E)(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)I)
(conj (owning_state_frame a b _ _ _ _ _ _ E H)(conj (band_state_frame head a b bs tx msg fence first region tab log buf E Px)(conj _ _)))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj Res0(conj (fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Mx) Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & Pm & Bm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries m bs tx msg fence first ca (ex_intro _ owns(conj Rm Own)) Al (proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark) Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
pose proof(deploy_mark_band ws m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(deploy_mark_protected m y ca r bs pl rows n bo arr tx log builder msg fence first head region tab buf
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Seed KeyGap B128 Pm)as Py.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj Py(conj (fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(La & Ra & Pa & Ba & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
pose proof(root_paid_band ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(root_protected head region tab ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout Cache La Read Held Seed KeyGap EndBuf Pa)as Pb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj Pb(conj (fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Pz & Bz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(gas_positions x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj (ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- split;[|exact Pz]. pose proof Lz as((_ & ((R1 & C1) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia) High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End QcYa.

Module QdvC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbk5 QbnZ QaZd QanG Qa8r Qayi.
Import QFM QYQ Q98 Qblk Qabj Qaus Q2V Qadf Qb5k Qb5l QVW QQs QbD5 QiY Qc1 QrK Q1g Qas QY QT QU Qdm Qap QaT QZ Qaq QaE QQ Qa6 Qab Qai QJ Qac Qag Qaa QaQ QN QpO Qha QG.
Import Qcd1 QOU QaDY QaPc QcCP Qcd2.
Import QamY Q6F Qbtw Qaz.
Import QcX6 QcYa.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Theorem reach_nonce_band start kb (x z last:S) ls rt val addr ev rec ca o:
code x=guest_table ->
QJ.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_collision_run s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
band_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F Outer KeyGap EndBuf
(p & v & final & At & CA & Val & L & (Stored & Res) & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(collision_sender x z p ls rt val addr C Ent A (proj1 M) At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp (proj1(proj1 St)) F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
assert(K:has_word u(strlit "sender_address")addr)by(unfold has_word;rewrite Loc by(right;reflexivity);exact Sender).
destruct(nonce_run u stop hit addr o (path_mapped _ _ _ _ Mp To) K F Arm)
as(en & fin & rv & after & Site & Init & Arg & Body & Out & Names & Next & Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G & D & B & W).
refine(conj(eq_trans(f_equal (@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal (@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal (@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le & _ & Hold).
destruct(gas_positions p p en ev rec Fr Gap (fun _ _=>eq_refl) G)as(Re & Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
pose proof(refund_storage start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path p en ev Fr G) Stored)as Storage.
pose proof(band_refund head p en bs tx msg fence first region tab log buf Outer KeyGap EndBuf (gas_refund_path p en ev Fr G) Res)as ResE.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj ResE(conj Storage(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
End Loss.
End QdvC.

Module QdvD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QKV QbDZ QaVz Qjw QhY Q7v Qvb QRO QQs Qak4 Qbdd QiY QaZg Qago QrK QE7 Qas QT QU Qm6 Qdm Qap Qaq Qak QaE Qi5 QQ Qa6 Qgc Qai QJ QaY Qac Qaa Qqy QN QG Qa8.
Import Qa8s QbNl QaPc QOU QaDY Q5O.
Import QbAK Qbtv Qbtw QamY QaE2 Qaq1 Q6F Qaz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem creation_sender_band head region tab input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
state_frame pre=state_frame en ->Live ev rec a pre ->clear_step en x ev ->
reached gc_body en(function_body guestFn_get_account)g ->
has_word g(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf pre ->
band_state head bs tx msg fence first region tab log buf post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post Outer KeyGap LogBuf EndBuf Prior.
pose proof(proj1(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_ & ((Rz & Cz) & _) & _) & _).
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa8.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:clear_step pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold clear_step;rewrite(f_equal globals E:globals pre=globals en),(f_equal (@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal (@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(clear_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block pre ws bs item (proj1 Cx) Placed)as(Low & End).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
refine(band_state_frame head z post bs tx msg fence first region tab log buf eq_refl _).
assert(Initial:band_state head bs tx msg fence first region tab log buf g).
{ refine(band_refund head pre g bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf (refund_memory pre g _) Prior).
destruct Frame as(Gl & Dom & Byte & Words).
refine(conj Gl(conj Dom(conj Byte _)));intros q B;apply Words;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct Initial as(Rg & Old).
pose proof(band_outer _ _ _ _ _ _ Outer Old)as Seed.
enough(Held:band_state g bs tx msg fence first region tab log buf z)
by exact(conj(proj1 Held)(band_frame_trans _ _ _ _ _ _ _ Old (proj2 Held))).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(account_band input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+ assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct(created_key_reads g bs tx msg fence first target Key (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_account_band input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
Qed.
End Loss.
End QdvD.

Module QdvE.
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
Import Qa4o QbAq QbnZ Qa1S Qbk1 QbwW Qbk2 Qjw QbnY Qa8r QbeZ Qblk QbAr QbEn Qbk3 Qbjb QbqE Qabj Qadf QbEo Qbdd Qayi QY QU Qav QiZ QnR QZ Qavc QbT Qa6 Qha Qks.
Import QcCO QcCN QcWu QcWv QcoS QcoT QcoU QbAF Qcd1 QaDY.
Import QKV QEO QaLk QYc QacC QbNj QbSD QbqF QaoS QbqG QTN Q7v Qs3 QQs Q89 QaE0 QWX QUC QrK Q1g QaB3 QTu Qas QT Qm6 Qdm Qap QaT QbM Qaq QaK Qjf Qtm QaE Qa4 Qp9 QPS Qku QaL QQ QaR QbO Qab Qai Qer Qct QJ Qac Qag Qaa QN QG Qaz Qa8.
Import QiY.
Import Qahj QcQ Qdl.
Import Qaxr QaL7.
Import QcoQ QbgW QOU QaqZ QbC.
Import QamY Qbtw Q6F QcX5 QdvC QcX6 QdvD QcX7 QcX8 QcX9 QbIY QcYa.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_band_case head region tab (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->readable_target bs tx msg fence first s ev ->
log_between s ev rec ->
(exists tail root stack,current_chain s ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid y r ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
record_words s pre rec ->upper_switch s pre ev rec ->readable_launcher bs tx msg fence first pre ->Q pre ->
evaluate(gc_body,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
readable_sender_getter en mid ev bs tx msg fence first o ->
band_state head bs tx msg fence first region tab log buf pre ->
band_state head bs tx msg fence first region tab log buf y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem creation_body_band head region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->outer_seed head bs tab ->128<=w2n buf ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
creation_open_band head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_band_case head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Outer B128 AboveBuf EndBuf Next. unfold creation_band_case.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs (tail & root & stack & Chain & Nest) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit) Initial.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(creation_sender_band s bs pl rows n bo arr tx log buf address msg fence first lo
head region tab input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP Outer KeyGap ltac:(lia) EndBuf Initial)as Wpost.
pose proof(creation_sender_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP)as Fresh.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(insufficient_refund_path _ _ ev rec o Mp Fr Sep (proj1(proj2(proj1(proj1 LivePost)))) Flow Tail)as[(Refund & Steps)|Warm].
- assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St & Back).
split;[exact(band_refund head _ y bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf Back Wpost)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(contract_allocation h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).
pose proof(reach_alive_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Outer KeyGap ltac:(lia) EndBuf
(reach_warm_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey (Transfer ca Safe) LivePost Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Fresh Wpost Outer KeyGap B128 Warm))as Alive.
destruct(reach_deploy_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Outer (proj2 Order) EndBuf Alive)as[(v & Lv & Sv & Rec & Handles & Reject & Path)|Deploy].
{ assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St & Back).
split;[exact(band_refund head _ y bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf Back (proj2 Sv))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold gas_cell in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:gas_cell pre pm0 32=gas_cell s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold gas_cell in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(reach_checks_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Outer KeyGap ltac:(lia) EndBuf Deploy)as Checks.
pose proof(reach_collision_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Before After
Layout Mp Fr Sep Stack Align Outer KeyGap B128 EndBuf Checks)as Collision.
pose proof(reach_nonce_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Sep Before After Flow Outer (proj2 Order) EndBuf Collision)as Nonce.
destruct(reach_band_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site (reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Outer AboveBuf EndBuf Nonce)
as(hit & entry & after & stop & sender & LiveU & Band & Slots & Held & Tables & St & Wafter & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(collision_refund after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(collision_refund_path after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y after stop ev rec r Me Fr Sep F Out (eq_trans Exit Final) Rf Pf)as(Sy & Back).
split;[exact(band_refund head _ y bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf Back Wafter)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log (BuilderKeyBuffer buf) RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(creation_exit_run _ _ _ _ _ _ _ Out Body (eq_trans Exit Final))
(reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA)) RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step Wafter).
+ intros l L;rewrite Hi,Slots,(Fields 88 (or_intror eq_refl))in L by lia;exact(log_between_switch _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(creation_sender_zero _ _ _ (proj1 Me) _ _ Caller).
* unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(transport_spill_links s after ev rec _ _ (proj2(proj2 Chain)) (proj1(nested_link_cells _ _ _ _ _ Nest)) _).
intros q0 ([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End QdvE.

Module QdvF.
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
Import QKV QEO QaLk QYc QacC QbNj QbSD QbqF QaoS QbqG QTN Q7v Qs3 QQs Q89 QaE0 QWX QUC QrK Q1g QaB3 QTu Qas QT Qm6 Qdm Qap QaT QbM Qaq QaK Qjf Qtm QaE Qa4 Qp9 QPS Qku QaL QQ QaR QbO Qab Qai Qer Qct QJ Qac Qag Qaa QN QG Qaz Qa8.
Import QiY.
Import Qahj QcQ Qdl.
Import Qaxr QaL7.
Import QcoQ QbgW QOU QaqZ QbC.
Import QamY Qdvt QdvE QcX5 QcX4 Qcph Q6F.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem create_dispatch_band anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=240 \/op=245) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
outer_seed anchor bs tab ->88<=w2n bs ->128<=w2n buf ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf s ->
band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) Old
Layout Good SP Outer BaseBS B128 AboveBuf EndBuf Prior.
pose proof Old as(Target0 & Marks & _).
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
pose proof(creation_launch_band anchor region tab input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Root Site Time Floor SP Before After Layout Good ltac:(exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1(proj1 X))))))
Outer BaseBS AboveBuf EndBuf KeyGap)as Launch.
pose proof(launch_open_band anchor region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Root Site Time Floor Order Before After Layout KeyGap Outer AboveBuf EndBuf Launch)as Opened.
pose proof(creation_body_band anchor region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Root Site Time Floor Order Before After Layout KeyGap Outer B128 AboveBuf EndBuf Opened)as Next.
refine(launch_band_dispatch s t anchor region tab op bs tx log buf msg fence first
Ms Outer (proj2 Order) EndBuf ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,function_body(opcode_decl op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
pose proof(creation_storage_setup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Write:forall pre rr,evaluate(creation_prefix second,h)=(rr,pre) ->launch_flow rr ->
band_state anchor bs tx msg fence first region tab log buf pre).
{ intros pre rr Prefix Fl0.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa8.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(creation_band_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab input ctxt s0 k sys s lower h pre false second rr ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Prefix Fl0
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E) Outer KeyGap ltac:(lia) EndBuf Prior)as(_ & _ & Held);exact Held. }
destruct(creation_run h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as((((_ & St & _) & _) & _) & _ & _ & _ & Y).
split;[exact(Write y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Read)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame y=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans (Throw ex Fail)(eq_trans Back (eq_sym Eq)))as Y.
split;[exact(band_state_frame anchor pre y bs tx msg fence first region tab log buf Y (Write pre _ Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(startup_stack_data pre y ev rec(f_equal (@memory_globals _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa8.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep (proj1 X) (Target0 ev E)
(log_between_packet _ _ _ (proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N)))) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _ (Write pre _ Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QdvF.

Module Qcej.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdvF QamY QbAL QaoS Qaxr QaB0 QTN Q6F QzI QmQ QWX QrK Q1g Qgu Qas QT QU Qap Qbf QaO QaE Qp9 QQ QaR QbO Qai QJ Qac Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Import ListNotations.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import SourceSemantics.

Import ListNotations.
Definition band_cleanup {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf :=
let I:=band_state head bs tx msg fence first owns tab log buf in
(forall mid fin,reached frame_iteration (dec_clock x) frame_finish_select mid ->state_frame mid=state_frame x ->
has_word mid(strlit "done")(n2w 1) ->evaluate(frame_finish_select,mid)=(None,fin) ->
state_frame y=state_frame fin ->I mid ->I fin).
Lemma band_writer_cover n:List.In n packet_writers ->
n=240 \/n=245 \/List.In n [241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164].
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)[240;245;241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164])packet_writers=true)
by(vm_compute;reflexivity).
intro I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v & In & Eq);apply N.eqb_eq in Eq;subst v.
destruct In as[<-|[<-|In]];auto.
Qed.
Theorem band_without_create input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
head_orders msg tx x ->w2n sponge_frontier<=w2n pl ->
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->88<=w2n bs ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
128<=w2n buf ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_cleanup head x t bs tx msg fence first region tab log buf ->
band_pending [241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding Good BaseBS Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf Fin.
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
assert(Kind:w2n op=240 \/w2n op=245).
{ destruct(band_writer_cover _ Writers)as[H|[H|H]];[auto|auto|contradiction]. }
assert(Eq:state_frame en=state_frame x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(path_clock_bound _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(create_dispatch_band head region tab (w2n op) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path (reached_trans _ _ _ _ _ _ At Site) Time _ Floor KeyGap Kind Fetch Call After Before
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(orders_memory msg tx x en eq_refl Orders)
(readable_same bs tx msg fence first x en Eq Read)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)
SP Seed BaseBS Low LogBuf EndBuf Ia).
- destruct Funding as(cut & pre & A & B & C & L & E & Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
Qed.
End Qcej.

Module Qcek.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaeW Qamg Q6F Qaq1 QaGY QY QT QHG Qre QZ QaE QoG QaQ Qam Qar Qaz Qad Qgo Qbe.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
 
Lemma journal_before_transaction {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo:
floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
transaction_fields_after_record x tx ->w2n tx<=lo ->w2n bs<=w2n tx ->
journal_group x log bs (w2n tx-w2n bs).
Proof.
intros(prior & State & Floor) Fields End Low.
destruct State as(count & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof Lay as(H & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & Bind & _).
destruct(Ext hp old fresh warm Lay)as(Group & _).
set(allrows:=inners++(old++fresh)++warm).
set(P:=fun tab=>exists i,w2n i<w2n count /\gas_cell x(journal_slot log i)0=Word tab).
destruct(select_journal_rows P allrows)as(items & ND & Sub & Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _ (conj ND _)))))).
- split.
+ intros r I;destruct(Sub r I)as(J & Q).
destruct(proj1 Group r J)as(R & Apart);split;[exact R|].
intros d l c k [[-> ->]|[-> ->]] Seg.
* destruct Q as(i & Lt & T).
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
assert(Bound:forall off,List.In off [16;32;48;64] ->gas_cell x tx off=Word(table_address r) ->
w2n tx<=w2n(table_address r)).
{ intros off Io S;destruct(journal_mutable_spec off Io)as(spec & Tin & _ & Eq);subst off.
pose proof(Fields spec _ Tin S);lia. }
pose proof(reusable_segment_above_address x hp r c k R Seg).
assert(A:w2n tx<=w2n(table_address r)).
{ destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- apply(Bound off);[cbn in Io|-*;tauto|exact S].
- apply(Bound 32);[cbn;auto|congruence].
- pose proof(Floor _ Reg);lia. }
unfold segment_apart;lia.
* apply(Apart log journal_bytes c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+ intros r q Ir Iq;exact(proj2 Group r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split.
2:{ intros t X;contradiction. }
intros i tab Lt T;apply Cover;[exists i;auto|].
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off [16;32;48;64] ->gas_cell x tx off=Word tab ->
exists r,table_address r=tab /\List.In r allrows).
{ intros off Io S;destruct(journal_mutable_spec off Io)as(spec & Tin & _ & Eq);subst off.
destruct(row_binding_member x tx _ _ spec Bind Tin)as(pre & q & post & E & ((_ & Sq) & _)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
+ apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+ apply(SlotMember 32);[cbn;auto|congruence].
+ destruct(Cv tab Reg)as(q & I & E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left].
Qed.

Lemma journal_band_frame {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo owns tab buf:
floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
transaction_fields_after_record x tx ->w2n tx<=lo ->88<=w2n bs ->
w2n(block_key_address bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
outer_seed x bs tab ->runtime_tables_owning x bs tx msg fence first owns ->
group_pass x y log ->band_frame x y bs tab log buf.
Proof.
intros Live Fields End Low Key LogHi Hi Seed Rt Pass.
destruct Rt as(h & os & fs & ws & Hp & _ & _ & Bt & Tx & Fm & M & H & _).
assert(Fit:forall u,heap_ptr_at x u ->w2n bs+(w2n tx-w2n bs)<=w2n u).
{ intros u Hu;unfold heap_ptr_at in Hp,Hu;rewrite Hu in Hp;injection Hp as <-;lia. }
destruct(Pass bs (w2n tx-w2n bs) (fun _=>False) Low ltac:(lia) Fit
(journal_before_transaction x bs pl rows n bo arr tx log address builder msg fence first lo Live Fields End ltac:(lia)))as(_ & Words).
destruct Seed as(_ & _ & L & R).
intros a P;apply Words;unfold contained_word.
destruct P as[A|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt log);lia);lia.
Qed.
End Qcek.

Module QcYb.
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
Import Qaw QaE2 Qcek QaUS Qcx QEf Q6F Qp5 Qaq1 Qc1 QmL QaKL Qas QY Qbn Qbf QbF Qeq QaE Qb1 QbA QQ QaR QdF Qab Qac QbL Qco QBT QaQ QN Qar Qaz Qok QauU QbV.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QaQ QaRF Qgu QY QmL QEf QaE QbXr Qac QJ QVz QdM QjH Qbf QgU Q4g QBT Qah Qer QU Qpj Qur.
Import Qcej QamY Qqy.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop)bs buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Let I:=(fun x:state 64 F=>runtime_tables_owning x bs tx msg fence first X /\band_frame head x bs tab log buf).


Definition band_child (x y:state 64 F):Prop:=
forall mid ep fin,reached frame_iteration (dec_clock x) frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->evaluate(child_arm,ep)=(None,fin) ->
state_frame y=state_frame fin ->G ep ->I ep ->I fin.

Theorem band_cleanup_child x y:
mapped x ->G x ->L x ->
w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(block_key_address bs)<=w2n log ->w2n log<=w2n buf ->
w2n buf<=w2n tx ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
outer_seed head bs tab ->band_child x y ->
band_cleanup head x y bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop) tab log buf.
Proof.
intros Mx Gx Live Fit Low Before Key Hi Bt After Addr Seed Child mid fin Site Frame Done Run End (Rm & Km).
destruct(finish_branches_root mid fin Done Run)as(ep & _ & Epi & Branch).
assert(M:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact Mx).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply beacon_live_frame;[exact Frame|exact Live]).
pose proof(band_outer _ _ _ _ _ _ Seed Km)as Em.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep M Gm Lm Fit Before After ltac:(lia) Addr Epi)as((Ge & Pres) & _ & _ & _ & Pass).
assert(Order:w2n tx<=w2n packet+96)by(edestruct Rm as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Gap & _);lia).
pose proof(journal_band_frame mid ep bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) X tab buf
Lm (proj2(proj1(proj2 Gm))) Order Low Key Hi Bt Em Rm Pass)as K.
pose proof(conj(Pres X Rm)(band_frame_trans _ _ _ _ _ _ _ Km K):I ep)as Ie.
destruct Branch as[(Stop & Root)|(Test & At & Arm)].
- destruct(evaluate_invariants _ _ _ _ Root)as(D & _ & B & _).
pose proof(mapped_preserved _ _ _ _ Epi M)as Me.
split.
+ refine(runtime_tables_heap_frame ep fin _ _ _ _ _ X (proj1 Ie) D B _ _).
* intros k InK;refine(run_keeps_key k(fun _=>false)_ (root_finish,ep)(proj1 Me) _ _ _ Root).
-- apply forallb_forall;intros item _;reflexivity.
-- destruct InK as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
* intros;now rewrite(root_restore_memory _ _ Root).
+ intros q InQ;rewrite(root_restore_memory _ _ Root);exact(proj2 Ie q InQ).
- exact(Child mid ep fin Site Frame Epi Test At Arm End Ge Ie).
Qed.
End Driver.
End QcYb.

Module QcYc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QjH Qau Qee Qff QbM Qer QN QQ Qlp Qah.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qp5 Qby QaK.
Import QaEj Qre QEf Qas QaE.
 
Import Qa7e QamY Q6F Qaz.
Theorem band_catch {F}(head s t:state 64 F)bs tx log buf msg fence first region tab:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
mapped s ->band_state head bs tx msg fence first region tab log buf s ->
driver_stack_placed t ->evaluate(child_catch,s)=(None,t) ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros Seed KeyGap EndBuf Ms Old Stack Run.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(ev & rec & Fr & Lo & Gap & Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(exception_catalog_footprint en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(band_low head s _ bs tx msg fence first region tab log buf Seed KeyGap EndBuf D B Keys _ Old).
intros q Q;apply Words;lia.
Qed.
End QcYc.

Module QcDB.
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
Import Qaw QaE2 Qcek QaUS Qcx QEf Q6F Qp5 Qaq1 Qc1 QmL QaKL Qas QY Qbn Qbf QbF Qeq QaE Qb1 QbA QQ QaR QdF Qab Qac QbL Qco QBT QaQ QN Qar Qaz Qok QauU QbV.
Import QcYb QcYc QbzX.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QaQ QaRF Qgu QY QmL QEf QaE QbXr Qac QJ QVz QdM QjH Qbf QgU Q4g QBT Qah Qer QU Qpj Qur.
Import Qcej QamY Qqy.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop)bs buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Let I:=(fun x:state 64 F=>runtime_tables_owning x bs tx msg fence first X /\band_frame head x bs tab log buf).


Definition band_finish_body (x y:state 64 F):Prop:=
forall mid ep fin en z result,reached frame_iteration (dec_clock x) frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->evaluate(child_arm,ep)=(None,fin) ->
state_frame y=state_frame fin ->state_frame en=state_frame ep ->
reached child_arm ep QcX.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(QcX.finish_body,en)=(Some result,z) ->
G en ->I en ->I z.

Theorem band_cleanup_body x y:
mapped x ->G x ->L x ->driver_stack_placed y ->
w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->
w2n buf<=w2n tx ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
outer_seed head bs tab ->band_finish_body x y ->
band_cleanup head x y bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop) tab log buf.
Proof.
intros Mx Gx Live Stack Fit Low Before Key Hi Bt After Addr Seed Child.
refine(band_cleanup_child head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab x y
Mx Gx Live Fit Low Before ltac:(lia) Hi Bt After Addr Seed _).
intros mid ep fin Site Frame Epi Test At Arm End Ge Ie.
assert(M:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact Mx).
pose proof(mapped_preserved _ _ _ _ Epi M)as Me.
destruct(beacon_child_exit ep fin Me Arm)as(en & z & Same & Visit & Exit).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Pass:forall a b,state_frame b=state_frame a ->I a ->I b).
{ intros a b E;exact(band_state_frame head a b _ _ _ _ _ _ _ _ _ E). }
specialize(Child mid ep fin en z).
destruct Exit as[(rv & Return & FrameZ)|(exn & Throw & h & u & H & Catch & U)].
- exact(Pass z fin FrameZ (Child _ Site Frame Epi Test At Arm End Same Visit (or_introl(ex_intro _ rv eq_refl)) Return Gen (Pass ep en Same Ie))).
- pose proof(Child _ Site Frame Epi Test At Arm End Same Visit (or_intror(ex_intro _ exn eq_refl)) Throw Gen (Pass ep en Same Ie))as Iz.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Same;exact Me).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact(mapped_preserved _ _ _ _ Throw Men)).
apply(Pass u fin U).
refine(band_catch head h u bs tx log buf msg fence first _ tab Seed ltac:(lia) Bt Mh (Pass z h H Iz) _ Catch).
change(driver_stack_placed(state_frame y))in Stack;rewrite End,U in Stack;exact Stack.
Qed.
End Driver.
End QcDB.

Module Qcel.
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
Import QT QN QU Qaj QmE QY QaC Qau Qaq QaK Qao QaZ QQ QaF QaN QdG Qa9 Qfo Qi9 Qah QaW QgE QHz QaM Qa1 QaI.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import QgH QaU Q2N Qo5 Qjp Qaj QHz Qat Qc7 QpI.
Import QZ Q0L Qeu Qae Qad.
Import Qcu Qa9e Qt9 QpE Qbk.
Import alignment.
Import QbC9 Qmg QjA Qi5 QaH QdP QtC Qct Qbz.

Import QMr QbG7 QZW Qci.
Import Qko QbLP QbQO QJ QaB Qdk QOw.
Import QLN QgD Qcq QOy Qabt QbLO Q0L.
Import QKc Qdh QdG QaG Qar Qgc.
Import Qb3A.
Import Qaf4 Qbny QaC5 Qby Q5i Qp5 Qas Qbn QkC Qfe Qgo QqE.
Import QbXm Qa7e QamY Q6F Qaz Qc1 Qaw Qam.
Theorem retdata_band {F}(head s t:state 64 F)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_return_floor s ev fence ->G s ->outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G M Fr Ix Valid Run Pl Bo Floor (Inv & (Warm & Fields) & Old) (_ & _ & Bt & Tk) High EndBuf (R0 & Old0).
destruct(beacon_retdata_frame s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run Floor)
as(Early & Accounts & Names & FT).
destruct(retdata_lookup_frame s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)
as(_ & (hp & old & fresh & warm & Lay & LK)).
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)
as(hs & top & Hs & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1 Lay)as(H & _ & _ & _ & Tx & _ & MF & _).
assert(hs=hp)by(unfold heap_ptr_at in H,Hs;rewrite H in Hs;now injection Hs);subst hs.

split.
- exact(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm (proj1 Lay) Hst Al Span BG TG D B LK _ R0).
- intros q Iq;rewrite Early;[exact(Old0 q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
Import Qxl QnI QsO QbC Qwu Qrh Qlp.
Theorem message_result_band {F}(head s t:state 64 F)p ev rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_return_floor s ev fence ->G s ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G Q M Fr Ix Valid Pl Bo Floor Inv Run Flow Seed High EndBuf B0.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
destruct(beacon_retdata head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Ix Valid SetData Pl Bo Floor Inv)as(GU & _).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Valid SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).

refine(band_low head u t bs tx msg fence first region tab log buf Seed High EndBuf D B _ Low _).
- intros k In;apply Keys;apply in_or_app;now right.
- exact(retdata_band head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab M Fr Ix Valid SetData Pl Bo Floor Inv Seed High EndBuf B0).
Qed.
End Qcel.

Module Qcem.
Import Qa5y QaGx QaY1 Qap.
Import QdR Qc5.
Import QbV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qaq.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QaC5 Qcyr Q5i QaoS QwC QdR Qtk Qaf Qac QbE.

Import Qb2.
Import QbWY QamY QaUS Q6F Qc1 Qaz QaE2.
Import Qaw QagY Qb5j Q1L Q7x Qas Qgh Qc5 QAJ QY QT Qt9 QQQ QU Qqq QZW Qwu Qrh QZ Qaq QaK Qmg QbC QQ QsO QnI Qa9E QaN Qct QaH Qqy QaQ QN Qam QaF Qxl QacV Qad QLN Qae.
Theorem beacon_rollback_band {F}(head s t:state 64 F)child bs pl rows n bo arr tx log buf cell dir msg fence first floor owns bound account storage tab region:
mapped s ->has_word s(strlit "child")child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
driver_orders bs pl bo msg tx head s ->child_access_rows s bound child account storage ->
child_message_links s child msg ->frame_record child ->
evaluate(rollback_child_call,s)=(None,t) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->region b len) ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros M Ch Cover Inv Orders Access Links Fr Call (_ & _ & Bt & Tk) High EndBuf IncludeR (Rt & Old).
pose proof(proj1 Inv)as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Gr & _).
destruct(rollback_warm_members s hp bound child msg old fresh warm account storage owns W Gr Access Links)as(_ & A & K).
pose proof Access as(AT & KT & _);pose proof Links as(LA & LK).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(AA:linked_slot s msg 152).
{ intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
exists account;split;[rewrite AT,LA;apply load_cell_word|exact A]. }
assert(AK:linked_slot s msg 160).
{ intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
exists storage;split;[rewrite KT,LK;apply load_cell_word|exact K]. }
destruct(beacon_access_rollback en last child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Name Cover
(beacon_runtime_frame s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Inv)
(proj1(proj1 Orders))
(beacon_link_frame s en msg 152 eq_refl AA)(beacon_link_frame s en msg 160 eq_refl AK) Links Fr Body)as(_ & _ & _ & _ & Early & _).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)en)as(k & Debit).
split.
- destruct(owned_access_rollback en last bs tx msg fence first (band_owns region bs buf) child bound account storage ret k M Name Fr
(child_access_rows_frame s en bound child account storage eq_refl Access) Links
(preserve_reservations_frame s en _ _ _ _ _ eq_refl _ Rt)
ltac:(left;apply IncludeR;left;left;left;split;reflexivity)
ltac:(left;apply IncludeR;left;right;split;reflexivity)
ltac:(left;apply IncludeR;right;split;reflexivity) Body Debit)as(_ & Post & _).
exact(preserve_reservations_frame last (set_locals(locals s)last) _ _ _ _ _ eq_refl _ Post).
- pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _).
intros q Iq;change(memory last q=memory head q);rewrite Early;[exact(Old q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
End Qcem.

Module QcYd.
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
Import QN QT QQ QaJ QU QZ QY Qmg QaK Qdh QaG Qaq QKc Qa77 Qatw QFe Qnz Q1V Qa4e Q4v Qt6 QKS QaW Qbny Qby Qp5 Qas QkC Qgo QqE QzB.
Open Scope N_scope.
Local Opaque guest_table evaluate.
 
Import Q5C QamY Q6F Qc1 Qaz.
Theorem beacon_success_band {F}(head s t:state 64 F) child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s ->
(forall hp old fresh warm,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence in
owned_merge_log s parent P /\repayment_union_sites s P) ->
evaluate(incorporate_success_call,s)=(None,t) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G M Fr Gap Ch (Stack & Handles) Pl Bo (Inv & (Warm & Fields0) & Old) Sites E (_ & _ & Bt & Tk) High EndBuf (R0 & Old0).
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp & old & fresh & warm & L).
destruct(Sites hp old fresh warm L)as(Own & Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
destruct(success_heap_growth s t hp M Ptr Al Limit E)as(top & P & A & Span).
pose proof(success_layout_away s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a [B|B];[exact(parent_log_band s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(success_call_owned_log_frame s t parent child hp R M Fr Gap (proj1 Stack) Ch Ptr Limit Band (or_introl(or_intror eq_refl)) Away Own Union E)as All.
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply All;now right).
assert(Keep:forall a,success_layout_cells bs tx msg ((old++fresh)++warm) parent a ->memory t a=memory s a)by(intros a Read;apply All;left;now left).
assert(Fields:forall i,List.In i success_parent_fields ->gas_cell t parent i=gas_cell s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>success_layout_key s t None key I (proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).

assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;now left).
split.
- refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layout P A Span _ _ Dom Byte LK _ R0);apply Keys;cbn;auto.
- intros q Iq;rewrite Early;[exact(Old0 q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
End QcYd.

Module QcYe.
Import Qaw.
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
Import QT QN QU Qaj QmE QY QaC Qau Qaq QaK Qao QaZ QQ QaF QaN QdG Qa9 Qfo Qi9 Qah QaW QgE QHz QaM Qa1 QaI.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import QgH QaU Q2N Qo5 Qjp Qaj QHz Qat Qc7 QpI.
Import QZ Q0L Qeu Qae Qad.
Import Qcu Qa9e Qt9 QpE Qbk.
Import alignment.
Import QbC9 Qmg QjA Qi5 QaH QdP QtC Qct Qbz.

Import QMr QbG7 QZW Qci.
Import Qko QbLP QbQO QJ QaB Qdk QOw.
Import QLN QgD Qcq QOy Qabt QbLO Q0L.
Import QKc Qdh QdG QaG Qar Qgc.
Import Qb3A.
Import Qaf4 Qbny QaC5 Qby Q5i Qp5 Qas Qbn QkC Qfe Qgo QqE.

Import Qp9 QQk QbXm QbWY QnI QsO QbC Qgh Qc5 QQP Qwu Qrh Qb2.
Import Qa7e QamY Q6F Qaz Qcel Qcem Qaw Qam.
Theorem failed_arm_band {F}(head s u t:state 64 F) child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in

joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_return_floor u parent fence ->G u ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf u ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Pl Bo Floor (Inv & Ord) Run Flow Seed KeyEnd EndBuf B0.
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_ & Ja & Ia & Va & High & _).
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(failed_accounting_index a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(accounting_valid_buffer a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr (proj1(proj1 Ia)) Va Account)as Vc.
pose proof(mapped_preserved _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:beacon_return_floor c parent fence).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->gas_cell c parent i=gas_cell u parent i).
{ intros i I;unfold gas_cell;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
unfold beacon_return_floor;rewrite(Keep 144 ltac:(tauto)),(Keep 216 ltac:(tauto));exact Floor. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(beacon_rollback_call head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) bound x y
M Name (fun _ _ W=>or_introl W) Inv Ord Ru (child_message_links_frame s u child msg Mem Links) Fc Roll)
as(Ta & Oa & _).
pose proof(beacon_failed_accounting head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
a c parent None Ma Act Fr Account(conj Ta Oa))as GC.
pose proof(beacon_rollback_band head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) bound x y tab _
M Name (fun _ _ W=>or_introl W) Inv Ord Ru (child_message_links_frame s u child msg Mem Links) Fc Roll
Seed KeyEnd EndBuf (fun _ _ W=>or_introl W) B0)as Ba.
destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
refine(message_result_band head c t failed_message_result parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab
(or_introl eq_refl) Mc Fr Ic Vc Pl Bo FC GC End Flow Seed KeyEnd EndBuf _).
refine(band_low head a c _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf D B (fun k _=>failed_accounting_key a c None k(proj1 Ma)Account) _ Ba).
destruct Fr as(Pf & Roof & _).
intros z Bound;apply(failed_accounting_frame a c parent None(proj1 Ma)Act Account z).
intros i I E;subst z;unfold accounting_slots in I;cbn in I.
change(w2n parent+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616 in *.
rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.

Qed.
End QcYe.

Module QcYf.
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
Import QN QU Qaq QQ QJ QZ QaK QaG QbK QnI Qc5 Qp9 Qmg Qcq QaW Qrh QLM Qb5 Qbo QbXn Qp5 Qr5 Qlp Qby Qas.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qa7e QamY Q6F Qaz Qcel Qcem Qaw Qam.
Section Suffix.
Context {F:Type}(head:state 64 F)(bs tx msg fence first tab log buf:word 64)(region:word 64 -> N -> Prop).
Context (Seed:outer_seed head bs tab)(High:w2n(block_key_address bs)+64<=w2n tx)(EndBuf:w2n buf<=w2n tx).
Let Good:=band_state head bs tx msg fence first region tab log buf.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)(builder_index_name true::catalog_opcode_keys)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)(builder_index_name true::catalog_opcode_keys)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma protected_copy(s t:state 64 F) hi:
mapped s ->hi+32<dimword 64 ->selected_output_range s scratchStart hi ->
evaluate(cleanup_copy,s)=(None,t) ->Good s ->Good t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(selected_copy_frame s t scratchStart hi(proj1 M) End Range Run)as K.
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ Kk) s t _ (proj1 M) Run). }
refine(band_low head s t bs tx msg fence first region tab log buf Seed High EndBuf Dom Be _ _ Gi);[intros;apply Keys;now right|intros;apply K;now left].
Qed.
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.
Lemma protected_release(s t:state 64 F) (ev:word 64) r:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(cleanup_release,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ Kk) s t _ (proj1 M) Run). }

refine(band_low head s t bs tx msg fence first region tab log buf Seed High EndBuf Dom Be _ _ Gi);[intros;apply Keys;now right|intros;apply HK;lia].
Qed.


Import Ql8 QEY Qnz Qcu Qt9 QsO Qux QbC Qah Qcm Ql5 QaK.
Import QbXm Qwu QzB Q1V QY.

Lemma protected_before_release root(start s t:state 64 F) kind r hi:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
hi+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart hi)) ->
evaluate(dispatch_before_release,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->selected_output_range u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms failed_message_arm u o (or_introl eq_refl)Arm Pick OK)|apply(Arms returned_message_arm u o (or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u (Some q) Pick Flow)).

- destruct(Transfer u None Pick (or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(protected_copy u t hi
(mapped_preserved _ _ _ _ Pick M) End (Imp eq_refl) Run Gu).
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run).
Qed.


Theorem protected_message_dispatch root(start s t:state 64 F) kind ev r hi:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record ev ->active_child s ev ->hi+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart hi)) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>protected_before_release root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u ev).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(protected_release u t ev _
Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.




End Suffix.
End QcYf.

Module QdvG.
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
Import QN QT QQ QaJ QU QZ QY Qmg QaK Qdh QaG Qaq QKc Qa77 Qatw QFe Qnz Q1V Qa4e Q4v Qt6 QKS QaW Qbny Qby Qp5 Qas QkC Qgo QqE QzB.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qa7e QamY Q6F Qaz Qcel Qcem Qaw Qam.
Import Qrh QcYd Q5C QcYe QcYf Qbn QbXm Qwu Qt9.
Import Qcmo QnI QJ Qp9 Qc5 Qcq Qr5 QaG Ql8 QLM QsO QbC.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem owned_band_dispatch root(start s u t:state 64 F) kind child parent previous rec r hi tab:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->active_child u parent ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->
has_word u(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch u ->
hi+32<dimword 64 ->
(forall p v,(p=failed_message_arm \/p=returned_message_arm) ->reached root start p u ->
evaluate(p,u)=(None,v) ->selected_output_range v scratchStart hi) ->

w2n child+280<=w2n parent ->
(forall hp old fresh warm,indexed_lookup_layout u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence in
owned_merge_log u parent P /\repayment_union_sites u P) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,u)=(Some r,t) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf u ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Above Sites Flow Run Seed KeyEnd EndBuf B0.
apply(protected_message_dispatch head bs tx msg fence first tab log buf _ Seed KeyEnd EndBuf root start u t kind parent r hi M K NC At Fr Ev High);[|exact Flow|exact Run].
intros p v o Which Site Arm OK;split;[|intros ->;exact(Range p v Which Site Arm)].
destruct Which as[->| ->].
- pose proof View as V;injection V as Mem Dom Be.
assert(Su:holds(suspended_output parent rec)(memory u))by(now rewrite Mem).
exact(failed_arm_band head s u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab
Joint Ch Fr Low Gap Parent M Name Active Buf (suspended_output_valid u parent rec _ _ _ _ _ _ _ _ _ _ _ _ Su)
View Pl Bo (or_introl(proj1 Su)) Gu Arm OK Seed KeyEnd EndBuf B0).
- unfold returned_message_arm in Arm,Site.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Arm OK)as(c & Succ & End).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Above Name Active Pl Bo Gu Sites Succ)as(Gc & Ic & Fields).
injection View as Mem Dom Be.
assert(Zero:gas_cell c parent 216=Word(n2w 0)).
{ rewrite Fields by(unfold success_parent_fields;cbn;tauto).
unfold gas_cell;rewrite Mem;exact(proj1 SO). }
refine(message_result_band head c v cleanup_result parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab
(or_intror eq_refl) (mapped_preserved _ _ _ _ Succ M) Fr Ic (or_introl Zero) Pl Bo (or_introl Zero) Gc End OK Seed KeyEnd EndBuf _).
exact(beacon_success_band head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab
M Fr Above Name Active Pl Bo Gu Sites Succ Seed KeyEnd EndBuf B0).
Qed.
End Dispatch.
End QdvG.

Module QdvH.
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
Import QN Qaq QQ QaG Qc5 Qp9 Qmg Qcq Qp5 Qr5 Qas Q5C QgD QY QT QcbU Q25 QafO QIO Qc6 QE1 QcX Qhf Qih QNG Qct QaC5 Q5i Qlp QeH Qby.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qa7e QamY Q6F Qaz Qcel Qcem Qaw Qam.
Import QdvG Qbn.
Theorem message_finish_band {F}(head s t:state 64 F) child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
startup_stack s child rec ->frame_link s rec parent previous kind message ->kind<>n2w 2 ->
w2n child+280<=w2n parent ->suspended_operand_stack s parent ->frame_record parent ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->placed_frame_buffer s parent ->holds(suspended_output parent rec)(memory s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
reserved_chain s bs tx msg fence first [(parent,previous)] ->full_packet s parent previous ->
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first ->log_above s parent fence ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(function_body guestFn_finish_child,s)=(Some result,t) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf s ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run Seed KeyEnd EndBuf B0.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words s t child rec parent previous kind message result OK (proj1(proj2 Stack))(proj1 Stack) Link Kind Run)
as(u & last & At & Ev & Cur & Ch & Ki & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply beacon_heap_transfer;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(parent_switch_index s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia) Saved (proj1 Joint))). }
assert(Bu:placed_frame_buffer u parent).
{ apply(buffer_fields_transfer s u parent);[rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ eapply reserved_chain_frame;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu)as Sites.
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
set(I:=band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf).
assert(Iu0:I u).
{ refine(band_low head s u _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Byte _ _ B0).
- intros;apply Keys;now right.
- intros;now rewrite Mem. }
assert(Gl:I last).
{ refine(owned_band_dispatch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
finish_body s s u last kind child parent previous rec result (w2n parent) tab Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Ev Iu Bu SO View
Pl Bo Gu Ki Kind At ltac:(change(dimword 64)with 18446744073709551616;lia) _ Above Sites Flow Dispatch Seed KeyEnd EndBuf Iu0).
intros p v Which _ Arm.
exact(beacon_output_range head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }

exact(band_state_frame head last t _ _ _ _ _ _ _ _ _ (eq_sym End) Gl).
Qed.
End QdvH.

Module QcDC.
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
Import Qaw QaE2 Qcek QaUS Qcx QEf Q6F Qp5 Qaq1 Qc1 QmL QaKL Qas QY Qbn Qbf QbF Qeq QaE Qb1 QbA QQ QaR QdF Qab Qac QbL Qco QBT QaQ QN Qar Qaz Qok QauU QbV.
Import QcYb QcYc QbzX.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QbXr QJ QVz QdM QjH Qbf QgU Q4g QBT Qah Qer QU.
Import Qcej QamY Qqy.
Import QaeW Qamg QEf QasX QzI Qp5 QaRF QWX Qc1 QmL QbpX Qgu QY Qpj Qur QaE Qp9 QQ Qac QaQ QN.
Import Qb4O QbkT Qanl Qaw Qas.
Import QcDB Qcc3 QdvH Q0j.
Section Driver.
Local Abbreviation F:=HostMemory.HostMemory.
Context (head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop)bs buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Let I:=(fun x:state 64 F=>runtime_tables_owning x bs tx msg fence first X /\band_frame head x bs tab log buf).


Definition band_creation_body (x y:state 64 F):Prop:=
forall mid ep fin en z result,reached frame_iteration (dec_clock x) frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->evaluate(child_arm,ep)=(None,fin) ->
state_frame y=state_frame fin ->state_frame en=state_frame ep ->
reached child_arm ep QcX.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(QcX.finish_body,en)=(Some result,z) ->
G en ->I en ->(exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\gas_cell en ptr 16=panSem.Word(n2w 2)) ->I z.


Theorem band_finish_split start x y:
mapped x ->G x ->L x ->
w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->
w2n buf<=w2n tx ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->outer_seed head bs tab ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
readable_launcher bs tx msg fence first x ->
band_creation_body x y ->
band_finish_body head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab x y.
Proof.
intros Mx Gx Live Fit Low Before Key Hi Bt After Addr Pl Bo Seed Sep Bank Joint Read Create
mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien.
assert(M:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact Mx).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply beacon_live_frame;[exact Frame|exact Live]).
assert(Cut:clock mid<=clock x)by(pose proof(reached_clock _ _ _ _ Site)as Hcut;change(clock mid<=clock x-1)in Hcut;lia).
destruct(cleanup_entry start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en M Gm Gen Lm Fit Before After ltac:(lia) Addr Frame Cut Sep Bank Joint Read Epi Test Same)
as[(Entry & _)|Tag].
- assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi M)).
destruct Entry as(J & child & rec & parent & prev & kind & message & St & Link & Kind & Above & Saved & Fr & Lo & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & Rlog).
exact(message_finish_band head en z child rec parent prev kind message _ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab
Men Gen J St Link Kind Above Saved Fr Lo Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Eval Seed ltac:(lia) Bt Ien).
- exact(Create mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien Tag).
Qed.
End Driver.
End QcDC.

Module QdvI.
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
Import Qcx QaDV QbIy QbIQ QV1 QhY QTN Qp5 Q6D Q9t QZ8 Q0r QmL Qcot QbgO Qcou QbNg QaXW Qco5 Q5D Q1L Q7x QNX QrK QaY7 QaKJ QbXE Qby Qas QY QU Qanl QZ QaK Qcq Qmg QaE Qp9 QQ QE1 QIO QnI Qct Qac QaP Qlp QaQ QN QeH QgD.
Import Qcnj.
Import QbXn.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qa7e QamY Q6F Qaz Qcel Qcem Qaw Qam.
Import QcYe Qbn.
Lemma switch_band (head mid x:S) bs tx msg fence first tab log buf region parent prev:
state_frame x=state_frame(switch_parent mid parent prev) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf mid ->
band_state head bs tx msg fence first region tab log buf x.
Proof.
intros X Seed KeyEnd EndBuf B0.
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal (@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal (@be _ _)X).
assert(Names:forall name,List.In name (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
refine(band_low head mid x _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Byte _ _ B0).
- intros;apply Names;now right.
- intros;now rewrite MemX.
Qed.

Lemma failed_creation_band (before s mid x v:S) o head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab child rec parent prev message rest:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
mapped s ->mapped mid ->G mid ->replay_extension s mid bs tx msg ->recovery_safe s mid child ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) ->
state_frame x=state_frame(switch_parent mid parent prev) ->
mapped x ->has_word x(strlit "child")child ->
evaluate(failed_message_arm,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf mid ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf v.
Proof.
intros G builder M Mid Gm Replay Safe Parked Return High X Mx Name Arm Flow PlF BoF Seed KeyEnd EndBuf B0.
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(recovery_away child a Fc(or_intror L)))).

pose proof Safe as(Keep & Keys).
assert(St:startup_stack mid child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(recovery_stack s mid child child Safe Fc (or_introl eq_refl) Pl). }

destruct(Replay
(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:joint_live bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_buffer s mid child child Safe Fc (or_introl eq_refl) B).
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_links s mid child child Safe Fc (or_introl eq_refl) msg Cells Links). }
pose proof(recovery_links s mid child parent Safe Fr (or_intror Above) msg Cells Parent)as Pm.
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal (@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal (@be _ _)X).
assert(Names:forall name,List.In name (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(BufferX:placed_frame_buffer x parent).
{ apply(buffer_fields_transfer mid x parent);[rewrite(f_equal (@globals _ _)X:globals x=globals(switch_parent mid parent prev));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr (or_intror Above) Buf). }
assert(Zero:gas_cell x parent 216=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal (@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal (@be _ _)X:be x=be mid);reflexivity. }
assert(Gx:G x).
{ eapply beacon_heap_transfer;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
refine(failed_arm_band head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix BufferX (or_introl Zero) View PlF BoF (or_introl Zero) Gx Arm Flow Seed KeyEnd EndBuf _).

exact(switch_band head mid x _ _ _ _ _ _ _ _ _ parent prev X Seed KeyEnd EndBuf B0).
Qed.
End QdvI.

Module QdvJ.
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
Import QagY QbIQ QbeV QTN QbNg Q1L Q7x QrK QaY7 Q5C Q25 QbXE Qas QY Qt9 QaW QU Qwu QNj Qnz Qanl QZ Qaq QaK Qmg QaE QbC QQ QIO Qct Qac QN Qxl Q1V QacV.
Import Qp5 Qlp Qby.
Open Scope N_scope.
Local Example tail_registered:forallb(fun k=>call_global_check k(preserves_key k 8)push_address)(builder_index_name true::catalog_opcode_keys)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qa7e QamY QcYd Qaz Q6F.
Theorem creation_result_band (head s t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first region tab:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow Seed KeyEnd EndBuf B0.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(creation_tail_run s t r ev empty (proj1 M) Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i [8;16;232] ->gas_cell x ev i=gas_cell s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !frame_slot_offset in Eq by lia;lia. }
pose proof(return_bank_frame s x ev rec Slots Bank)as Bk.
assert(Sx:startup_stack x ev rec).
{ split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite frame_slot_offset in A by lia;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
refine(band_low head s t _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Be _ _ B0).
- intros k InK;rewrite(f_equal (@globals _ _) End:globals t=globals z),<-G.
apply Keys;apply in_or_app;now right.
- intros;rewrite(f_equal (@memory _ _) End:memory t=memory z);apply W;assumption.
Qed.

Theorem creation_success_band (head u v:S) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
creation_success_ready head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->
evaluate(successful_create_result,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf u ->
band_state head bs tx msg fence first region tab log buf v.
Proof.
intros builder Mu Fr Low Gap Above Ch Pl Bo
(Gu & Iu & Bank & Cu & Pu & Logs & Fu & ReservedLog & Clear & Capacity) Arm Ok Seed KeyEnd EndBuf B0.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(cleanup_step_then incorporate_success_call create_success_tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(Gc & Ic & Fields).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
pose proof(mapped_preserved _ _ _ _ Succ Mu)as Mc.
refine(creation_result_band head c v parent previous o bs pl rows n bo arr tx log buf msg fence first region tab
Mc Fr Low Gap Bc Ic Tail Ok Seed KeyEnd EndBuf _).
exact(beacon_success_band head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ Seed KeyEnd EndBuf B0).
Qed.
End QdvJ.

Module QcYg.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcx QkM QcDg QaDV QbSA QbYl QcXe QbIQ QaaR QcdW QcDh QhU QEf Q6D Q0r QcDf Q5D QNX Q9s QrK Q1g QaY7 QaKJ Qas QY Qah QjD Qcm QcX Qrh QpJ Qanl QaK QaE QbS QEY QQ Qab QJ Qac QaP Qaa QN QG Qcu.
Import Qcmo QmL Qp5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QU QcYf QamY QdvI QdvJ Q6F Qaz Qaw Qbn.
Lemma select_creation_band input ctxt s0 k start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result tab:
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start before ->
epilogue_protected before en ->suspended_clear before msg ->
(exists ws item,live_cache before ws item /\live_cache en ws item) ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first en ->
return_parent before en child rec parent prev (n2w 2) message rest ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) en ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) ->
mapped en ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start QcX.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
(forall sn mid,state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
returned_deposit en sn mid child message ->gas_cell mid child 160=panSem.Word(n2w 0) /\
(forall low,allocated_through low(globals en) ->allocated_through low(globals mid)) /\
((exists L,floored_rows en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L /\
~floored_rows mid bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L) ->
False) /\
(exists ws item,live_cache en ws item /\cache_placed mid ws bs /\cache_locations pl bs msg item /\
cache_prefix mid ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)) ->
creation_resume head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
let I:=band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop) tab log buf in
(forall sn mid,reached QcX.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid ->
I en ->I mid) ->I en ->I z.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M D Boot Root Result Cache (sn & mid & u & last & Site & Frame & K & Ch & Ms & Pre &
Gm & Mm & Records & Replay & High & Keys & Choice & At & Child & Kind & Msg &
Shift & Dispatch & End & Mark & Mem & Saved) Outer KeyEnd EndBuf I ProtectPrefix Ie.
pose proof(ProtectPrefix sn mid Site Frame K Ch Ms Pre Gm Ie)as Im.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root At)as StartU;rewrite Boot in StartU.
destruct(installed_frame_words input ctxt s0 k _ _ u(strlit "evm_empty") D StartU (or_introl eq_refl))as(e0 & Empty0).
pose proof Target as(_ & _ & _ & _ & _ & _ & _ & ParentFrame & _).
assert(Arms:forall t o,evaluate(dispatch_before_release,u)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
I t).
{ intros t o PrefixRun Flow.
destruct(creation_arm_at _ en u t child e0 o At Kind Child Empty0 PrefixRun Flow)
as(p & v & Name & Which & Seen & Run & FrameV).
set(x:=set_var(strlit "empty")(ValWord e0)u)in *.
assert(Eq:state_frame x=state_frame u)by reflexivity.
enough(BothEnd:I v)by exact(band_state_frame head v t _ _ _ _ _ _ _ _ _ FrameV BothEnd).
assert(Cell:gas_cell u child 160=gas_cell mid child 160).
{ unfold gas_cell;rewrite(f_equal memory Shift:memory u=memory mid);reflexivity. }
rewrite Cell in Which.
{ destruct Choice as[F|(Z & Ret & Rest)],Which as[(F' & P)|(Z' & P)];try contradiction.
- subst p.
pose proof Parked as(_ & ev & r & par & pr & tag & m & (_ & _ & (empty & Empty) & _) & _).
pose proof Target as(_ & _ & _ & Fr & _ & _ & _ & _ & _ & Act & _).
assert(Me:mapped sn)by(change(mapped(state_frame sn));rewrite Frame;exact M).
assert(Ae:active_child sn child)by(change(active_child(state_frame sn)child);rewrite Frame;exact Act).
assert(Ee:FLOOKUP(globals sn)(strlit "evm_empty")=Some(ValWord empty))
by(rewrite(f_equal globals Frame:globals sn=globals en);exact Empty).
destruct(deposit_outcome head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en sn mid child message empty (proj1 M) Me
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) en sn Frame Le)
Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_ & Protect & _)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].

exact(failed_creation_band before en mid x v o head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab child rec parent prev message rest
M Mm Gm Replay (recovery_from_frame en sn mid child Frame Protect) Parked Target High (eq_trans Eq Shift)
(path_mapped _ _ _ _ M Seen) Name Run Flow Pl Bo Outer KeyEnd EndBuf Im).
- destruct(Cache sn mid Frame Pre Ret)as(_ & Grow & Reduce & Prefix).
destruct Rest as(Live & Setter & Words).
pose proof Prefix as(ws & item & Old & _ & _ & New).
pose proof(creation_success_parent start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
Bx Prot Safe Caches (ex_intro _ ws(ex_intro _ item(conj Old(proj1 New)))) M Mm Gm Setter Parked Target High Words Grow
(eq_trans Eq Shift)(saved_exit_frame en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_ & _ & _ & _ & Bottom & Room & Ahead & Fr & Gap & _).
subst p.
refine(creation_success_band head x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab
(path_mapped _ _ _ _ M Seen) Fr ltac:(lia) Gap ltac:(lia) Name Pl Bo Ready Run Flow Outer KeyEnd EndBuf _).
exact(switch_band head mid x _ _ _ _ _ _ _ _ _ parent prev (eq_trans Eq Shift) Outer KeyEnd EndBuf Im).
} }
enough(BothEnd:I last)by exact(band_state_frame head last z _ _ _ _ _ _ _ _ _ (eq_sym End) BothEnd).
change(evaluate(Seq dispatch_before_release cleanup_release,u)=(Some result,last))in Dispatch;
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(dispatch_before_release,u))as[[q|]t]eqn:Body in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Body).
+ exact(Arms last _ Body (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Body Mu)as Mt.
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,u)(proj1 Mu)dispatch_before_release_check None t Body);exact(proj1 Saved). }
exact(protected_release head bs tx msg fence first tab log buf _ Outer KeyEnd EndBuf t last parent _
Mt ParentFrame Ev Dispatch (Arms t None Body(or_introl eq_refl))).
Qed.
End QcYg.

Module Qcen.
Import Qcc QcJ.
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
Import QFM QaDV QbSc Qco4 Qb4P QbYl QaQS QcDi Qcec Qbqp QbSN QEf QaB0 QTN Qp5 QWX QmL Qco6 QNX QrK Q1g QaKJ QY QT Qav Qap Qbf QaE QQ Qa6 Qab Qai QJ Qac Qaa QN QG QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QjH QnF QiY QcYg QamY Q6F Qaz Qaw Qbn QU QcX Qpj Qur QjD Q6D QNX QbNg Qas.
Definition band_deposit (start sys head:S) bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:Prop:=
let I:=band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop) tab log buf in
forall x en child rec parent prev message rest,
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start x ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first en ->
return_parent x en child rec parent prev (n2w 2) message rest ->
reached (function_body guestFn_process_unchecked_system_transaction) sys QcX.finish_body en ->
readable_target bs tx msg fence first en child ->gas_cell en child 112=panSem.Word message ->bank_excludes_record en child rec ->
mapped en ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) en ->
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
forall sn post,reached QcX.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,post) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop post ->
I en ->I post.
Theorem finish_creation_band input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let lo:=w2n packet+96 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys frame_finish_select mid ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
state_frame mid=state_frame(dec_clock x) ->clock mid<=clock x ->
G mid ->beacon_live bs pl rows n bo arr tx log buf address msg fence first lo mid ->
storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
readable_launcher bs tx msg fence first mid ->suspended_clear mid msg ->
log_packet_head mid bs pl rows n bo arr tx log buf address msg fence first lo ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_deposit start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab ->
let I:=band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop) tab log buf in
forall y ep en z result,evaluate(epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select mid child_arm ep ->
evaluate(child_arm,ep)=(None,y) ->state_frame en=state_frame ep ->reached child_arm ep QcX.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(QcX.finish_body,en)=(Some result,z) ->
forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->gas_cell en ptr 16=panSem.Word(n2w 2) ->I en ->I z.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr X Cut Gmid L Cmid Bx Rmid Clear Logs Outer KeyEnd EndBuf Deposit I
y ep en z result Epi Test ArmPath Arm Same Visit Flow Run ptr Ptr Two Ien.
pose proof(path_mapped _ _ _ _ Mstart (reached_trans _ _ _ _ _ _ Sys Path))as Mm.
change(state_frame mid=state_frame x)in X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite <-X;exact Mm).
pose proof(readable_same bs tx msg fence first mid x (eq_sym X) Rmid)as Ready.
pose proof(suspended_same mid x msg (eq_sym X) Clear)as Safe.
destruct(cleanup_epilogue start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid x (eq_sym X) Gmid)
(storage_layout_frame start mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (eq_sym X) Cmid) Bx
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo mid (dec_clock x) (eq_sym X) Logs)
Fit Before After Low Addr X Epi Test Same)as(M & Ge & Ce & H & R & Cache & _).
pose proof Bx as(Sep & Bank & Joint).
destruct(selected_parent start x ep en Bank Test Same H)as(child & rec & parent & prev & kind & message & rest & Target).
pose proof Target as(Chain & Link & _ & _ & _ & _ & _ & _ & _ & _ & Cur & _ & _ & Tag & _).
rewrite Cur in Ptr;injection Ptr as <-;rewrite Tag in Two;injection Two as ->.
pose proof(cleanup_parked start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same)as Parked.
pose proof(cleanup_parent_live start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en child rec parent prev (n2w 2) message rest Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same Target)as ParentLive.
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mm L Before After Low Addr Epi)as Restore.
pose proof(call_records_trans x mid en tx msg (call_records_frame x mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
pose proof(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ ArmPath Visit))as Here.
assert(Matched:gas_cell x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(creation_matches x (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws & item & L0 & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base).
exists prior;split;[now exists rn,L0|exact Base]. }
destruct(deposit_head x en (set_clock k s0) bs tx msg fence first child rec parent prev message rest
(proj1(proj2 Bx)) H Calls R (proj1 Ready child (proj1 Chain)) Matched Target)as(Loc & Match0 & Ex).
refine(select_creation_band input ctxt s0 k start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result tab Pl Bo Bx H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M D eq_refl (reached_trans _ _ _ _ _ _ Sys Here) Flow _ _ Outer KeyEnd EndBuf (Deposit x en child rec parent prev message rest Bx Parked Target Here Loc Match0 Ex M Ge Live Ce) Ien).
{ intros sn post Frame Pre Ret.
destruct(deposit_head x en (set_clock k s0) bs tx msg fence first child rec parent prev message rest
(proj1(proj2 Bx)) H Calls R (proj1 Ready child (proj1 Chain)) Matched Target)as(LocS & MatchS & ExS).
exact(returned_cache kb input ctxt s0 k lower sys head x en sn post bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
D Mstart (declaration_base guestAst _ s0 D) Sys Here
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(creation_handoff input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Mstart (declaration_base guestAst _ s0 D) Sys Here
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK
(proj1(proj2 Bx)) H Calls R (proj1 Ready child (proj1 Chain)) Matched Parked Target M Ge Live Fit Low Addr Flow Run).
Qed.
End Qcen.

Module QcYh.
Import Qcc QcJ.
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
Import QFM QaDV QbSc Qco4 Qb4P QbYl QaQS QcDi Qcec Qbqp QbSN QEf QaB0 QTN Qp5 QWX QmL Qco6 QNX QrK Q1g QaKJ QY QT Qav Qap Qbf QaE QQ Qa6 Qab Qai QJ Qac Qaa QN QG QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QjH QnF QiY QcYg QamY Q6F Qaz Qaw Qbn QU QcX Qpj Qur QjD Q6D QNX QbNg Qas.
Import Qcen QcDC Q0j.
Theorem finish_band_at_iteration input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let lo:=w2n packet+96 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
G x ->beacon_live bs pl rows n bo arr tx log buf address msg fence first lo x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
readable_launcher bs tx msg fence first x ->suspended_clear x msg ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_deposit start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab ->
band_creation_body head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab x y.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr Gx L Cx Bx Rx Clear Logs Outer KeyEnd EndBuf Deposit
mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien (ptr & Cur & Tag).
assert(Cut:clock mid<=clock x)by(pose proof(reached_clock _ _ _ _ Site)as Hcut;change(clock mid<=clock x-1)in Hcut;lia).
exact(finish_creation_band input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab
D Mstart Sys (reached_trans _ _ _ _ _ _ Path Site) Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr Frame Cut
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo x mid Frame L)
(storage_layout_frame start x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Cx) Bx
(readable_same bs tx msg fence first x mid Frame Rx)
(suspended_same x mid msg Frame Clear)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x mid Frame Logs)
Outer KeyEnd EndBuf Deposit fin ep en z result Epi Test At Arm Same Visit Flow Eval ptr Cur Tag Ien).
Qed.
End QcYh.

Module QdvK.
Import Qap QaGx.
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
Import QbI QFM QcnK QaAl QaxP QEf Qp5 QbDP QmL Qago QaXU QaDd Qas QY QT QU Qhx QnR QaE QbT QQ Qab QJ QaY Qac Qaa QaQ QN Qam QDT Qbk Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QZ QamY Q6F Qaq1 Qaz Qaw Qbn.
Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Theorem hash_entry_tx (s t:state 64 F)ptr len key st pad frontier ret:
mapped s ->G s ->Live s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
reached(function_body guestFn_set_code)s set_code_updates en /\
mapped en /\G en /\Live en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")len /\
has_word en(strlit "code")ptr /\has_word en(strlit "addr")key /\
(forall a,query_words hp 32 a ->contained_word hp 32 a) /\
hash_reservations s en bs tx msg fence first hp /\call_records s en tx msg /\replay_extension s en bs tx msg /\
epilogue_protected s en /\setter_band s en pl tx /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp & os & fs & ws & H & Al & Cap & BT & TF & FM & MF & FH & _).
destruct(hash_before_updates s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en & fin & Visit & Hash & Narg & Loc & Top & Span & Gl & D & B & W & Updates & End).
set(next:=heap_next hp(n2w 32))in *.
assert(Align:aligned 3 next)by exact(aligned_heap_next _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(beacon_read_heap head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
M Gs PL Before ltac:(lia) Output Array Floor H Top Align ltac:(lia) _ _ _ _ D B _).
5:{ intros a [Lo|[E|(_ & _ & Sfront & _)]] EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
- apply W;[lia|now left]. }
all:try intros [];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L;apply Band;lia).
pose proof(hash_live s en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) hp next
Before After H Align ltac:(lia) Gl D B Above Ls)as Le.
destruct(hash_resources s en bs pl rows n bo arr tx log builder msg fence first hp next
(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))
(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))
H Top Align Span Gl D B Above)as(P & C & R).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj (fun q L (U:w2n q+8<=w2n tx)=>Band q L ltac:(lia))(conj Updates End))))))))))))))).
- unfold has_word;rewrite Loc by discriminate;exact Code.
- unfold has_word;rewrite Loc by discriminate;exact Addr.
- intros x(j & Jj & ->);unfold contained_word.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
rewrite(query_cell_address hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+ intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+ split;[exact D|intros low(p & Ptr & Bound)].
exists next;split;[exact Top|rewrite(heap_fold s hp p H Ptr)in Bound;lia].
Qed.
End Hash.

Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(function_body guestFn_set_code).

Context (outer:word 64)(Seed:outer_seed head bs outer)(KeyEnd:w2n(block_key_address bs)+64<=w2n log)(Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let Q:=(fun x y:state 64 F=>band_frame x y bs outer log buf).
Let B:=band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) outer log buf.
Lemma setter_tx_to_band x y:
setter_band x y pl tx ->Q x y.
Proof.
intros R a W;apply R;destruct Seed as(_ & _ & Bt0 & Tk);destruct W as[H|[->| ->]];
try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
Theorem setter_protected_rule (s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->G s ->Live s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->B s ->
(forall x y v tab desc hash,reached root s(function_body guestFn_jset)x ->
mapped x ->Progress s x hash ->B x ->(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\Q x y) ->
(forall b x y v hash,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->Progress s x hash ->B x ->has_word x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\Q x y) ->
Step s t /\B t.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run Time Bs0 Publish Account.
destruct(hash_entry_tx head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor s t ptr len key st pad frontier ret M Gs Ls Code Len Addr Scratch Low Run)
as(en & fin & hp & Visit & Me & Ge & Le & Hash & Narg & Ptr & Key & Words & Own & C & R & High & Preserved & Updates & Back).
pose proof(setter_hash_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);exact T. }
assert(AfterCall:forall b x y v,reached set_code_updates en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x /\mapped x /\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose (I:=fun x=>Progress s x hp /\Q s x).
assert(Next:forall x y,I x ->Step x y /\Q x y ->I y).
{ intros x y (Px & X) (E & Y).
exact(conj(setter_advance head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)(band_frame_trans _ _ _ _ _ _ _ X Y)). }
assert(Move:forall x y,mapped y ->state_frame y=state_frame x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
- exact(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- intros a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Here:forall x,I x ->B x).
{ intros x (((_ & _ & _ & Pass & _) & _) & W);destruct Bs0 as(Rt & BW).
exact(conj(Pass _ Rt)(band_frame_trans _ _ _ _ _ _ _ BW W)). }
assert(Pfin:I fin).
{ refine(setter_updates en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates (conj Initial(setter_tx_to_band _ _ Preserved))).
- intros x (((Gx & _) & _) & _);destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
+ exact(setter_effect_alloc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+ apply setter_tx_to_band;intros q _ Bound;apply(table_older_words _ _ _ _ Frame).
destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as PtrHeap.
rewrite (heap_fold x h p H PtrHeap);lia.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Publish x y v tab desc hp Site Mx (proj1 Px) (Here x Px) Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Account b x y v hp Which Site Mx (proj1 Px) (Here x Px) (Inh key Key) Body Ty)). }
pose proof(Move fin t (mapped_preserved _ _ _ _ Run M) Back Pfin)as Last;exact(conj(proj1(proj1 Last))(Here t Last)).
Qed.

End Rule.
End QdvK.

Module QdvL.
Import Qcc QcJ.
Import Qap QaGx.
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
Import QbI Qjw QEf Qp5 QcUe QcnL Qago QcUf Qa3c QaXU Qas QY QT QU Qap Qaq Qq1 QaE QbT QQ Qa6 Qab Qai QJ QaY Qc9 Qaa QaQ QN Qam QG QdJ.
Import QdvK Qbtv QbAK QamY Q6F QaE2 Qaq1 Qaz Qaw Qbn QkH QRO QasU Qi5 QaH.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_band_protected outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let region:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let B:=band_state head bs tx msg fence first region outer log buf in
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B s ->
mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab desc hash,reached main sys(function_body guestFn_jset)x ->
mapped x ->Progress s x hash ->B x ->setter_child x child rec bs tx msg ->
(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\band_frame x y bs outer log buf) ->
(forall x y v hash,reached main sys(function_body guestFn_modify_state_commit)x ->
mapped x ->Progress s x hash ->B x ->setter_child x child rec bs tx msg ->has_word x(strlit "addr")key ->
evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\band_frame x y bs outer log buf) ->
Step s t /\B t.
Proof.
intros D start G Live main Step Progress region B Seed KeyEnd Hi Bt B0 Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Publish Commit.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->setter_child x child rec bs tx msg).
{ intros x h ((_ & _ & Safe & _ & _ & Replay) & _);exact(setter_child_frame s x child rec bs tx msg Fr Safe Replay Child). }
refine(setter_protected_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor outer Seed KeyEnd Hi Bt s t ptr len key st pad frontier ret lower M Gs Ls Code Len Addr Scratch Low Body (N.le_trans _ _ _ Time End) B0 _ _).
- intros x y v tab desc h Hit Mx Px Bx.
exact(Publish x y v tab desc h (reached_trans _ _ _ _ _ _ Path Hit) Mx Px Bx (Keep x h Px)).
- intros b x y v h Which Hit Mx Px Bx Key Run Ty.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Bx Cx Key Run Ty)].
destruct Cx as(St & Buf & Links & Reads);destruct Px as((Gx & Lx & _ & Pass & _) & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(created_key_keep s x bs tx msg fence first key Pass K)]. }
split;[exact(proj1(readable_setter_get_account input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Lx Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run))|].
pose proof(runtime_tables_with_packet x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop (proj1(proj1 Gx)))as RM.
destruct Bx as(Rt & W);pose proof(band_outer _ _ _ _ _ _ Seed W)as Ox.
assert(SB:w2n sponge_frontier<=w2n bs)by lia.
destruct Ready as[LowKey|Held].
+ destruct Reads as(Cache & Idx & _).
assert(Mode:lookup_key x bs tx key).
{ destruct LowKey as[L|H];[exact(paid_low_key x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first key (conj RM(conj Cache Idx)) L)|now left]. }
destruct(key_facts_of_lookup x bs tx key Idx Mode)as(Kp & Kb).
exact(proj2(account_band input ctxt s0 k x y v lower outer buf log region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (reached_trans _ _ _ _ _ _ Sys Site) U P Run Ty RM SB key Kp Kb Key Rt Ox KeyEnd Hi Bt)).
+ destruct(created_key_reads x bs tx msg fence first key Held (proj1(proj2 Reads)))as(Tk & Bk).
exact(proj2(resident_account_band input ctxt s0 k x y v lower outer buf log region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (reached_trans _ _ _ _ _ _ Sys Site) U P Run Ty RM SB key Tk Bk Key Rt Ox KeyEnd Hi Bt)).
Qed.
End QdvL.

Module QdvM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QEf QbRj Qas QY QT QU QaE QQ Qab QJ Qac QbL Qhr Qhw QauP QN Qam QsM Qar QG Qad Qd4 Qb2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QaGY Q6F Qaq1 QHG Qgo Qaz QZ.
Theorem owner_journal_band {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first (packet:word 64) address off tab key value ret outer:
let builder:=BuilderKeyBuffer buf in
mapped start ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In off [16;48;64] ->gas_cell s tx off=Word tab ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached QG.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
transaction_fields_after_record s tx ->outer_seed s bs outer ->88<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_frame s t bs outer log buf.
Proof.
intros builder Ms (prior & (rn & L & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & Cv) & _)
Before After Field Slot T K V At Run Fields (_ & _ & Bt & Tk) Low KeyEnd EndBuf.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame QG.entry_call start s t hp log tab key value ret M H Lim Fit Journal Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(replay_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv ltac:(left;exists off;split;[cbn in Field;cbn;tauto|exact Slot]))as(r & Addr & Ready & Apart).
destruct(O hp rn H N off Field)as(q & Sq & Tr & Far & _).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1 Tr)Ready);congruence).
subst q.
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Rs:truncate_row en next r).
{ apply(truncate_row_raise_bound en hp next r);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp r Tr De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp r b len Tr Seg).
pose proof(Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
rewrite <-Addr in Te.

assert(Above:w2n tx+72<=w2n(table_address r)).
{ rewrite Addr;destruct(journal_mutable_spec off ltac:(cbn in Field|-*;tauto))as(spec & Tin & _ & Eq);subst off.
exact(Fields spec _ Tin Slot). }
set(X:=fun (b:word 64)n=>b=bs /\n=w2n tx-w2n bs).
assert(Sep:apart_from X r).
{ intros b len0 c k [-> ->] Seg;pose proof(reusable_segment_above_address s hp r c k Ready Seg).
unfold segment_apart;lia. }
intros a W.
assert(Bounds:w2n bs<=w2n a /\w2n a+8<=w2n tx /\(w2n a+8<=w2n log \/w2n log+journal_bytes<=w2n a)).
{ destruct W as[Hq|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply(separated_row_set_word en fin next r key value rv a (proj1 Rs) Hen (proj2 Span) Me Te Ke Ve Ev).
exists bs,(w2n tx-w2n bs).
refine(conj Low (conj _ (conj _ (conj (proj1(apart_as_segments _ r)Sep _ _ (conj eq_refl eq_refl)) _))));
unfold contained_word;lia.
- apply Jf;lia.
Qed.
End QdvM.

Module QdvN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYn Qdu Qaw QcnR QEf Qp5 QbRj Qago Qas QY QT QU QcS QnR QaE QQ Qa6 Qab QJ Qac QbL Qia QaGz Qhw QauP QN Qam QsM Qar QG Qaz QtD Qbv QaJ Qad Qbe QaS Qd4 Qb2.
Import Q6F Qaq1 QHG QZ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem clear_buffer_protected (root:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
outer_seed head bs root ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->
band_frame s t bs root log buf.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf) PL After Bo Arr Floor (Lo & Hi) Gap Key Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BaseTx & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _).
pose proof(w2n_lt hp)as Dim.
destruct(storage_key_range s t (block_key_address bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl & W).
intros (_ & _ & Bt & Tk) KeyEnd EndBuf Base a Aw;apply W.
destruct Aw as[A|[->| ->]];try rewrite frame_slot_offset by lia;lia.
Qed.
Theorem clear_mark_protected (root:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped s ->G s ->Live s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
outer_seed head bs root ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->
band_frame s t bs root log buf.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf) After Order K Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BaseTx & TF & FM & Top & Fit & _ & Ts & _ & Tx & _).
set(builder:=BuilderKeyBuffer buf).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx (table_address item) key (proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(clear_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm _ Lay (proj2 Slot))
as(r & Addr & Ready & Apart).
rewrite <-Addr in T.
pose proof(reusable_ready_frame s en hp r Entry Ready)as Re.
intros (_ & _ & Bt & Tk) Gap EndBuf Base a Aw.
pose proof(proj2(proj1(proj2 Gs))spec (table_address item) Member (proj2 Slot))as Up.
assert(Above:w2n tx<=w2n(table_address r))by(rewrite Addr;lia).
set(X:=fun (b:word 64)n=>b=bs /\n=w2n tx-w2n bs).
assert(Sep:apart_from X r).
{ intros b len c k [-> ->] Seg;pose proof(reusable_segment_above_address s hp r c k Ready Seg).
unfold segment_apart;lia. }
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
apply(separated_row_set_word en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
exists bs,(w2n tx-w2n bs).
subst key;destruct Order as(Lo & Hi).
refine(conj Base(conj _ (conj _ (conj (proj1(apart_as_segments _ r)Sep _ _ (conj eq_refl eq_refl)) _))));[lia|lia|].
unfold contained_word;destruct Aw as[A|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem clear_delete_protected (root:word 64) {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
gas_cell s tx 32=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached QG.entry_call start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
outer_seed head bs root ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->
band_frame s t bs root log buf.
Proof.
intros G Live Ms Gs Ls.
pose proof Ls as
(prior & (rn & L & N & C & D & Tg & R & O & E & Cv) & Pf).
intros PL Before After Bo Arr Floor Slot T K At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:base log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BaseTx & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
pose proof(Fields spec tab Member Slot)as Gap.
pose proof D as(h0 & outer & rws & _ & _ & Id & (_ & Sl & _ & _ & H0 & _ & J & Cap & (Tr & LogO & _) & _) & _).
pose proof(heap_fold s hp h0 H H0)as Eq;subst h0.
pose proof(proj2 Sl)as S0;rewrite Slot in S0;injection S0 as Eq;subst tab.
assert(Bound:w2n tx+72<=w2n address)by congruence.
assert(FitLog:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(returning_jdel_writer_frame QG.entry_call start s t hp log (table_address outer) key rn ret M H Lim FitLog J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
{ intros _ _ _ _ q _;now rewrite(f_equal fst Same:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
assert(Rs:truncate_row en next outer).
{ apply(truncate_row_raise_bound en hp next outer);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp outer Tr De Be).
intros b len a Seg C0.
pose proof(row_segments_below s hp outer b len Tr Seg).
pose proof(journal_before_linked_row s hp log outer Tr LogO log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
destruct(replay_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L (table_address outer)
Lay E Cv ltac:(left;exists 32;split;[cbn;tauto|exact Slot]))as(r & Addr & Ready & Apart).
assert(r=outer)by(exact(reusable_address_unique s hp hp r outer Ready(proj1 Tr)Addr));subst r.
pose proof(runtime_delete_writes en fin outer next rv (proj1 Rs)(proj1 Me)Te Ev)as W.
intros (_ & _ & Bt & Tk) KeyEnd EndBuf Base a A.
assert(BoundsA:w2n a+8<=w2n tx /\(w2n a+8<=w2n log \/w2n log+journal_bytes<=w2n a)).
{ destruct A as[In0|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c & k & Hit & Aw).
pose proof(reusable_segment_above_address s hp outer c k Ready Hit).
unfold contained_word in Aw;lia.
- apply Jf;lia.
Qed.
End QdvN.

Module QdvO.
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
Import QdvN Q6F Qaq1.
Import Qdu QcUa QcnP QbXN QaUQ QbXM QcnO Qbqn QEf Qp5 Qago QaXU QY QT QU QaE QQ Qa6 QJ Qag Qaa QN QG Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear := (function_body guestFn_destroy_storage).

Theorem clear_protected_effects (root:word 64) input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Write:=fun x y=>Step x y /\gas_cell y tx 32=gas_cell x tx 32 /\band_frame x y bs root log buf in
mapped start ->mapped s ->reached QG.entry_call start clear s ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->storage_key_order bs tx ->
evaluate(clear,s)=(Some(panSem.Return ret),t) ->
outer_seed head bs root ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->
Step s t /\band_frame s t bs root log buf.
Proof.
intros D start G Live Step Write Map M Site Gs Ls PL Before After Output Array Floor Order Body Seed KeyEnd EndBuf Base.
assert(Buf:forall x y v,mapped x ->G x ->Live x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
evaluate(function_body guestFn_sk_make,x)=(Some(panSem.Return v),y) ->
w2n(block_key_address bs)+64<=w2n log ->Write x y).
{ intros x y v Mx Gx Lx Key Run Gap.
destruct(clear_buffer head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia) Array ltac:(lia) Order Gap Key Run)as(A & B & _).
exact(conj A(conj B(clear_buffer_protected root head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia) Array ltac:(lia) Order Gap Key Run Seed KeyEnd EndBuf Base))). }
assert(Mark:forall x y,mapped x ->G x ->Live x ->has_word x(strlit "k")(block_key_address bs) ->
evaluate(mark_read_call 24 "k",x)=(None,y) ->Write x y).

{ intros x y Mx Gx Lx K Run.
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(A & B & _).
exact(conj A(conj B(clear_mark_protected root head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run Seed KeyEnd EndBuf Base))). }
assert(Delete:forall x y v tab key,reached QG.entry_call start(function_body guestFn_jdel)x ->
mapped x ->G x ->Live x ->gas_cell x tx 32=Word tab ->
has_word x(strlit "t")tab ->has_word x(strlit "key")key ->
evaluate(function_body guestFn_jdel,x)=(Some(panSem.Return v),y) ->Write x y).
{ intros x y v tab key Hit Mx Gx Lx Slot T K Run.
destruct(clear_delete start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run)as(A & B & _).
exact(conj A(conj B(clear_delete_protected root start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run Seed KeyEnd EndBuf Base))). }
pose proof(proj1(proj1 Gs))as(_ & _ & _ & _ & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof Ls as(_ & (_ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & _) & _) & _) & _).
destruct(clear_storage_key input ctxt s0 k s clear s bs tx log D Site (reached_root _ _) Bs Ts J BT)as(Key & Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A & I & Wx)(B & K & Wy);exact(conj(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)(fun a C=>eq_trans(Wy a C)(Wx a C)))). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx & Lx & _) & _).
apply(Join x y W);split.
- exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia) Array ltac:(lia) x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
intros a C;now rewrite(f_equal fst E:memory y=memory x). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Buf x y v Mx Gx Lx K Run Gap))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Mark x y Mx Gx Lx K Run))).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & Eq & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Delete x y v tab key (reached_trans _ _ _ _ _ _ Site Hit) Mx Gx Lx (eq_trans Eq Sl) T K Run))).
- exact(Lift s M(conj(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl (fun _ _=>eq_refl)))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S & _ & W);exact(conj S W).
Qed.
End QdvO.

Module QdvP.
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
Import Qbqn QEf Qp5 Qago QaXU Qas QY QT Qzy QyY QU QaE QQ Qab QJ Qac Qag Qazi QN.
Import Qaq1.
Open Scope N_scope.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).
Local Lemma lookups:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.

Theorem commit_protected_effects (outer:word 64) (s t:state 64 F) key ret:
mapped s ->G s ->Live s ->has_word s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->band_frame s x bs outer log buf ->
gas_cell x tx 16=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")key ->has_word x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y /\band_frame x y bs outer log buf) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y /\band_frame x y bs outer log buf) ->
Step s t /\band_frame s t bs outer log buf.
Proof.
intros M Gs Ls Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step s y /\band_frame s y bs outer log buf).
assert(Lift:forall x,mapped x ->Step s x ->band_frame s x bs outer log buf ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx & Lx & _).
split;[|intros a C;rewrite(f_equal fst E:memory y=memory x);exact(Wx a C)].
exact(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(returning_indexed_commit_frame s t ret P(proj1 M) _ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx & Wx).
assert(Next:Step x y /\band_frame x y bs outer log buf ->P(state_frame y)).
{ intros (Sy & Wy).
pose proof(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx Sy)as St.
exact(Lift y(mapped_preserved _ _ _ _ Eval Mx)St (fun a C=>eq_trans(Wy a C)(Wx a C))). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+ rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof Sx as(Gx & _);destruct(proj1(proj1 Gx))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands s x tx(proj1 M)Site Ts)as(tab & k & value & _ & Slot & T & _ & V).
exact(Journal x y v tab value Site Mx Sx Wx Slot T(modify_state_commit_journal_key s x key(proj1 M)Addr Site)V Eval).
+ rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;split;[|intros a C;now rewrite(f_equal fst E:memory y=memory s)];exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End QdvP.

Module QdvQ.
Import Qcc QcJ.
Import Qap QaGx.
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
Import QbEa QcUb QcUc Qjw QcAX QcnJ QEf QcUd QbAk Qp5 Qago QcUg Qa3c QaXU Q8v QT QU Qap Qaq Qq1 QaE QbT QQ Qa6 Qai QJ Qc9 Qaa QN QG QdJ.
Import QdvL QamY Q6F QaE2 Qaq1 Qaz Qaw Qbn Qas QdvM QdvO QdvP.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_band_complete_protected outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let region:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let B:=band_state head bs tx msg fence first region outer log buf in
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B s ->88<=w2n bs ->
mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
Step s t /\B t.
Proof.
intros D start G Live main Step Progress region B Seed KeyEnd Hi Bt B0 Base Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body.
refine(setter_band_protected outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Seed KeyEnd Hi Bt B0 Map Sys Path U P Time Gs Ls Child PL Before After ltac:(lia) Array ltac:(lia) Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ _).
{ intros x y v tab desc hash Site Mx ((Gx & Lx & _) & Hash) Bx _ Q T K V Slot Run _.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(hash_publication start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy & Regions & Records).
pose proof(hash_history start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q Before After Slot T K V At Run)as Ly.
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto) Slot T K V At Run)as(Safe & Replay & Preserved).
split;[|exact(owner_journal_band start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v outer
Map Lx Before After ltac:(cbn;tauto) Slot T K V At Run (proj2(proj1(proj2 Gx))) (band_outer _ _ _ _ _ _ Seed (proj2 Bx)) Base KeyEnd Bt)].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
}
intros en fin rv hash Site Me ((Ge & Le & _ & ToEntry & _) & _) Ben Ce Ke Run _.
assert(Keep:forall x,Step en x ->setter_child x child rec bs tx msg).
{ intros x (_ & _ & Safe & _ & _ & Replay);exact(setter_child_frame en x child rec bs tx msg Fr Safe Replay Ce). }
refine(commit_protected_effects head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) outer en fin key rv Me Ge Le Ke Run _ _).
- intros x y v tab value Hit Mx Sx Wx Slot T K V Eval.
pose proof Sx as(Gx & Lx & _ & ToJournal & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(created_key_keep en x bs tx msg fence first key ToJournal
(created_key_keep s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(account_publication start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Gy & Ly & Regions & Records).
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto) Slot T K V (reached_trans _ _ _ _ _ _ Sys Here) Eval)as(Safe & Replay & Preserved).
split;[|exact(owner_journal_band start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v outer
Map Lx Before After ltac:(cbn;tauto) Slot T K V (reached_trans _ _ _ _ _ _ Sys Here) Eval (proj2(proj1(proj2 Gx))) (band_outer _ _ _ _ _ _ (band_outer _ _ _ _ _ _ Seed (proj2 Ben)) Wx) Base KeyEnd Bt)].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx & Lx & _).
exact(clear_protected_effects outer input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Map Mx (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site Hit)) Gx Lx PL Before After Output Array Floor Order Eval Seed KeyEnd Bt Base).
Qed.
End QdvQ.

Module QdvR.
Import Qcc QcJ.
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
Import Qjw QcA1 QaaR QEf Qp5 QiY Q0r Qago QcUh Qa3c QccN QY QT QcX Qap Qaq QaE QQ Qa6 Qai QJ Qc9 Qaa QN QG Qad Qbk QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QdvQ QamY Qa7e Qaq1 Q6F QaE2 Qaz Qaw Qbn Qas QZ.
Theorem deposit_protected outer input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let B:=band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop) outer log buf in
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B en ->88<=w2n bs ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped en ->G en ->Live en ->setter_child en child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first en child ->gas_cell en child 112=panSem.Word message ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->

returned_deposit s en mid child message ->
B mid.
Proof.
intros D start G Live main B Seed KeyEnd Hi Bt B0 Low Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Loc Msg Fr Rlo Gap Ret.
destruct Child as((A & Cur & (ew & Empty) & Stack) & Buf & Links & Reads).
destruct(deposit_heap_entry head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) s en mid child message M A Fr Ge Le Ret)
as(x & y & rv & hp & len & key & At & Heap & Mx & Gx & Lx & Ax & H & Code & Len & Addr & Cell & _ & _ & Res & Calls & R & Safe & Zero & Body & Back & Dom & Byte).
assert(Sep:readable_key bs tx msg fence first x key).
{ destruct Loc as(pm & addr & Ptr & Field & Held & Where).
rewrite Msg in Ptr;injection Ptr as <-.
assert(E:gas_cell x message 32=gas_cell en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold gas_cell;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(recovery_away _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as <-.
destruct Held as[K|K];[now left|right;exact(created_key_keep en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(setter_sponge start x y rv Map Base (reached_trans _ _ _ _ _ _ Sys Hit) Body)as Scratch.
destruct(R Reads)as(Rx & Cells).
assert(Cx:setter_child x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(recovery_stack en x child child Safe Fr(or_introl eq_refl) Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl) Buf).
- split;[exact(recovery_links en x child child Safe Fr(or_introl eq_refl) msg Cells Links)|exact Rx]. }

assert(Bx:B x).
{ destruct B0 as(Rt & W);split;[exact(Res _ Rt)|].
intros q A0;rewrite <-(W q A0);apply(table_older_words _ _ _ _ Heap).
destruct(proj1(proj1 Ge))as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Heap)as H0.
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct Seed as(_ & _ & Bt0 & Tk);destruct A0 as[Inside|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
destruct(setter_band_complete_protected outer input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key
sponge_state_address sponge_pad_address sponge_frontier rv D Seed KeyEnd Hi Bt Bx Low Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch (conj Sponge (N.le_refl _)) Body)as(_ & By).
refine(band_low head y mid bs tx msg fence first _ outer log buf Seed ltac:(lia) Bt Dom Byte _ _ By).
- intros;now rewrite(f_equal snd Back:globals mid=globals y).
- intros;now rewrite(f_equal fst Back:memory mid=memory y).
Qed.
End QdvR.

Module QdvS.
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
Import QFM QbeW QbR0 QKo QV1 QEf Qp5 Qc1 QmL Qas QY QT QU QJj Q1K QxC QN5 QKR QaEj QZ Qaq QaK Ql5 QaE QiL QQ Qac QkA QN Qad Qao Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa7e QamY QaE2 Qcek Q6F QaAP QaeW Qaq1 Qaz Qaw Qbn QaUS QaQ.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Context (tab:word 64)(Seed:outer_seed head bs tab)(Bs:88<=w2n bs)(Key:w2n(block_key_address bs)+64<=w2n log)
(Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let region:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop.
Let I:=band_state head bs tx msg fence first region tab log buf.
Lemma band_recovery (s t:state 64 F) child:
frame_record child ->recovery_change s t child ->I s ->I t.
Proof.
intros Fr C B0;pose proof C as(Keys & D & B & _).
refine(band_low head s t bs tx msg fence first region tab log buf Seed ltac:(lia) Bt D B _ (recovery_low s t child Fr C) B0).
intros;now rewrite Keys.
Qed.
Lemma band_replay (s t:state 64 F):
w2n msg+176<=w2n packet ->G s ->Live s ->preserves_reservations s t bs tx msg fence first ->group_pass s t log ->I s ->I t.
Proof.
intros Fit Gs Ls Pres Pass (Rm & Km).
pose proof(band_outer _ _ _ _ _ _ Seed Km)as Em.
assert(Order:w2n tx<=w2n packet+96)by(edestruct Rm as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Gap & _);lia).
pose proof(journal_band_frame s t bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96) _ tab buf
Ls (proj2(proj1(proj2 Gs))) Order Bs ltac:(lia) Hi Bt Em Rm Pass)as K.
exact(conj(Pres _ Rm)(band_frame_trans _ _ _ _ _ _ _ Km K)).
Qed.
Theorem caught_deposit_band(s en z h last t:state 64 F) child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
I s ->I t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Is.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(recovery_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(recovery_live head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).
destruct(handler_replay_path h u Mh Restore)as(e & w & E & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu & Pres) & High & Replay & Records & Pass).
pose proof(mapped_preserved _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:active_child u child)by(unfold active_child;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:has_word u(strlit "err")err)by(unfold has_word;rewrite(frame_slot_sound _ failed_create_restore eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }

exact(band_recovery u t child Fr Change (band_replay h u Fit Gh Lh Pres Pass (band_recovery s h child Fr Fee Is))).
Qed.
End Handler.
End QdvS.

Module QdvT.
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
Import QFM QaAP QaDT Q7w QEf Qp5 QZ8 Qc1 QmL Qas QY QT QU QjD QcX QZ Qaq QaK QaE QQ QJ Qac QaQ QN Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.



Definition returned_deposit {F}(s en mid:state 64 F) child message:Prop:=
gas_cell en child 160=panSem.Word(n2w 0) /\
exists d done rv,reached finish_body s(function_body guestFn_create_finish)d /\
has_word d(strlit "child")child /\has_word d(strlit "msg")message /\state_frame d=state_frame en /\
evaluate(function_body guestFn_create_finish,d)=(Some(panSem.Return rv),done) /\state_frame mid=state_frame done.

Import QdvS QamY Qcen Q6F Qaz Qaw Qbn.
Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).


Context (tab:word 64)(Seed:outer_seed head bs tab)(Bs:88<=w2n bs)(Key:w2n(block_key_address bs)+64<=w2n log)
(Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let region:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop.
Let I:=band_state head bs tx msg fence first region tab log buf.
Theorem deposit_outcome_band (s en mid:state 64 F)child message empty:
code s=guest_table ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s creation_finish_prefix en ->has_word en(strlit "kind")(n2w 2) ->
has_word en(strlit "child")child ->has_word en(strlit "msg")message ->
evaluate(creation_finish_prefix,en)=(None,mid) ->
I en ->returned_deposit s en mid child message \/I mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Ien.
destruct(classic(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(creation_failed_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)
as((Gm & Pres) & (High & Keys & _) & Replay & Records & Pass).
exact(band_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs Key Hi Bt
en mid Fit Ge Le Pres Pass Ien). }
destruct(deposit_frames _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(caught_deposit_band head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs Key Hi Bt
en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Ien).
Qed.
End Prefix.
End QdvT.

Module QcYi.
Import Qcc QcJ.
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
Import QnF Qcx QRH QkM Qcn4 QcCI Qb4H QaaR QhU QEf Qvb Qp5 Q6D Q9t QiY QmL QNX Qa3c Q8v Q9s QrK Qas QY QT Qah QjD QcX Qap QaK QaE QQ Qa6 Qab Qai QJ Qac Qaa QN QG QkW QdJ.
Import QaP.
Import QcdV QpJ.
Import QcCJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QdvR Qcen QdvT QamY Q6F Qaz.
Theorem band_deposit_complete input ctxt s0 k lower sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
outer_seed head bs tab ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
w2n msg+176<=w2n packet ->w2n tx+72<=w2n address ->
band_deposit start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab.
Proof.
intros D start G Live main Map Base Sys Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Seed Bs KeyEnd Hi Bt Fit Addr
before s child rec parent prev message rest Bx
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
Path Loc Msg _ M Gs Ls _ en mid Site Frame K Ch Ms Pre Gm Is.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s en Frame Ls)as Le.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
pose proof(f_equal (@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal (@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev & Rc0 & _);unfold active_child in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Rc0;injection Rc0 as <-.
pose proof(joint_to_reads s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first J)as Reads.
assert(Child:setter_child s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-;exact B.
- destruct J as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-;exact Links. }
pose proof(setter_child_frame s en child rec bs tx msg Fc (setter_full s en(epilogue_frame s en Frame))
(replay_frame s en bs tx msg Frame) Child)as Ce.
assert(Loce:readable_target bs tx msg fence first en child)by exact(readable_target_frame bs tx msg fence first s en child Frame Loc).

pose proof(band_state_frame head s en _ _ _ _ _ _ _ _ _ Frame Is)as Ie.
pose proof Stack as(_ & _ & (empty & Empty) & _).
assert(Ae:active_child en child)by(unfold active_child;now rewrite Gl).
destruct(deposit_outcome_band head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs KeyEnd Hi Bt
s en mid child message empty (proj1 M) Me Ge Le Fit Before After ltac:(lia) Addr Fc Ae ltac:(now rewrite Gl)
Site K Ch Ms Pre Ie)as[Ret|Done];[|exact Done].
exact(deposit_protected tab input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message
D Seed KeyEnd Hi Bt Ie Bs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi Ret).
Qed.
End QcYi.

Module QcYj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbiS QlA Qbqd Qcx QFM Q1J QKV Qabj QbiX QaoS QaB0 QhY QbbB QTN Q7v QqJ QQg QasX QzI Qamj Qbs2 Qa5P Qbk9 QWX QbnM Qbtd QaXR Qbla QbgL Qbe5 Qavx QbgM Qbk8 Qagn QbiV QbnL QbkX Qbql QrK Q1g QaJ7 Qbqs Qgu Qas QY QT Qav QMy QfD QhB QiD Qiy Qap QdR QaT QZ Qbf QcY QaK Qak Qtm QaE Qp9 Qlo QqL QQ QbO Qpg Qab Qai QJ Qac Qaa QN QG Qaz Qgo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.

Import QcDu QbAL QamY Q6F Qaz QaO.
Import ListNotations.
Theorem band_self_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record s tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & LiveRows)
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & _) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
unfold active_child in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
intros Seed KeyGap LogBuf EndBuf Old.
exact(band_self_dispatch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first (n2w 0) address lo L0 head region tab buf
D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Seed KeyGap LogBuf EndBuf Old LiveRows Fetch Call).
Qed.

Theorem band_without_self input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record x tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
readable_launcher bs tx msg fence first x ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_pending [71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(N.eq_dec (w2n op) 71)as[Hit|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|Bad];[congruence|contradiction]. }
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(band_self_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor _ Before After
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read) Seed KeyGap LogBuf EndBuf Ia).
change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
Qed.
End QcYj.

Module QcDD.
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
Import QN QZ QY Qaq Q1V.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QNG.
Import Qhf Qih.
Import Q25 QaQ Qar Qfq Q4v QaH.
Import QGm QarV Qatx QKc Qdh Qa2 Qef QjA Qmg Qgh Qc5 QwC Qd4 QbL Qaw Qam QaJ QU Qb2 QbE.
Import ListNotations.

Import BBCopy Qik Qcx QaeF QEO Qaxr QarV QbDN QaHu Qaxq Qs3 Qvb QrK Qas QT Qah QdR QaT QaE Qdh QQ QaR QbO Qab Qai QJ Qaa QN QG Qad.

Import Qaz Q1m QLT QamY QaE2 Qaq1 QaUS Q6F Qiy QP1.

Lemma band_log_storage {F}(s:state 64 F)ev rec l bs tx msg fence first hp region:
full_packet s ev rec ->gas_cell s ev 88=panSem.Word l ->
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first region ->heap_ptr_at s hp ->
frame_log_storage s ev l hp (fun a=>w2n a+8<=w2n tx \/frozen_lookup s hp bs tx msg region a).
Proof.
intros(tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(l0 & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & _) & _) L Res Lay Hs.
rewrite L in Slot;injection Slot as <-.
pose proof(frozen_lookup_below s hp bs tx msg fence first region Lay Hs)as Below.
pose proof Lay as(h0 & os & fs & wm & Hp & Al & Hi & F1 & F2 & F3 & F4 & F5 & _).
unfold heap_ptr_at in Hp,Hs;rewrite Hs in Hp;injection Hp as <-.
change(w2n hp<=scratchStart)in Hi.
exists data,count,cap;split;[exact Hs|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a A;assert(B:w2n a+8<=w2n hp)by(destruct A as[LowA|Look];[lia|exact(Below a Look)]).
split;[exact B|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above & owns & Rt & O).
destruct A as[LowA|(old & fresh & warm & L1 & L2 & L3 & Gr & A)];[lia|].
destruct(reserved_lookup_apart s bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(equal_memory_rows s s hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows s s hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(equal_memory_rows s s hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.

Theorem band_log_step start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo owns tab:
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n(block_key_address bs)+64<=w2n tx ->
log_ready s bs tx msg fence first ->outer_seed head bs tab ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first owns tab log buf s ->
band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros main builder M Base U P Root Path At Time Funding Range Fetch Call After Ready Seed EndBuf (Group & Old).
pose proof Group as(hp & os & fs & wm & H & _ & _ & Bt & _).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Funding)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(band_log_storage s ev rec l bs tx msg fence first hp _
(proj1(proj1(proj2 X))) (proj2(proj2(proj2 X))) (Ready ev E) Group H)as Storage.
destruct(copy_cells s ev Buf Arena (Copy ev E))as(H32 & H64 & Gas & Align & _).
pose proof(log_protected_dispatch start s t root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Ms N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)as Foot.
pose proof Foot as(St & Bs & Ts & Keep & High & top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split.
- apply(reserved_tables_across_layout_frame s t bs tx msg fence first hp top _ Group H Pt Al Span Bs Ts Dom Byte).
intros o f w O F0 W G a A;apply Keep;right;exists o,f,w;auto.
- apply(band_frame_trans head s t bs tab log buf Old).
intros a A;apply Keep;left.
destruct Seed as(_ & _ & BaseTab & Key).
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.

Import QaQR QbAL Qbf QcY Qac.
Lemma band_without_logs start sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo owns tab:
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n(block_key_address bs)+64<=w2n tx ->
log_ready x bs tx msg fence first ->outer_seed head bs tab ->w2n buf<=w2n tx ->
band_pending [93;160;161;162;163;164] head x y bs tx msg fence first owns tab log buf ->
band_pending [93] head x y bs tx msg fence first owns tab log buf.
Proof.
intros main M Base U P Root Path At Time Funding Low Ready Seed EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(N.le_gt_cases 160 (w2n op))as[L|L];[destruct(N.le_gt_cases (w2n op) 164)as[R|R]|].
- assert(Rdy:log_ready en bs tx msg fence first).
{ intros ev E l data cap Slot Data Cap Small LowD.
destruct(Ready ev E l data cap Slot Data Cap Small LowD)as(Away & region & Rt & O).
split;[exact Away|exists region;split;[exact(beacon_runtime_frame_only x en bs tx msg fence first region eq_refl Rt)|exact O]]. }
exact(band_log_step start sys head en u lower (w2n op) bs pl rows n bo arr tx log buf address msg fence first lo owns tab
M Base U P Root Path (reached_trans _ _ _ _ _ _ At Site) Time Funding (conj L R) Fetch Call Low Rdy Seed EndBuf Ia).
- exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn [List.In] in Other |- *;intuition lia) Call End Ia).
- exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn [List.In] in Other |- *;intuition lia) Call End Ia).
Qed.
End QcDD.

Module QcYk.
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
Import Qaw QaE2 Qcek QaUS Qcx QEf Q6F Qp5 Qaq1 Qc1 QmL QaKL Qas QY Qbn Qbf QbF Qeq QaE Qb1 QbA QQ QaR QdF Qab Qac QbL Qco QBT QaQ QN Qar Qaz Qok QauU QbV.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition cache_safe_row {F}(last:state 64 F) row:=
forall ws item,live_cache last ws item ->apart_from(instance_segments row)item.
Lemma band_final_rows {F}(s t:state 64 F)bs tx msg fence first owns buf:
runtime_tables_owning s bs tx msg fence first(band_owns owns bs buf) ->
memory t=memory s ->rows_at_base t bs(band_end buf).
Proof.
intros(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & _ & _ & G & _)
Mem hp items B Ready q I b n Seg.
destruct(aligned_rows s t bs _ _ _ (fun _ _=>ltac:(unfold gas_cell;now rewrite Mem)) B O q I)as(r & Ir & E).
assert(J:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
destruct(proj1 G r J)as(R & Apart).
assert(r=q).
{ rewrite <-(read_reusable_instance s h r R),<-(read_reusable_instance t hp q(fresh_instance_is_reusable t hp q(Ready q I))),E.
unfold read_table_instance,read_table_word,gas_cell;now rewrite Mem. }
subst r;exact(Apart _ _ b n (or_intror(conj eq_refl eq_refl)) Seg).
Qed.

Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop)bs buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Let I:=(fun x:state 64 F=>runtime_tables_owning x bs tx msg fence first X /\band_frame head x bs tab log buf).

Theorem band_driver endrun ret lower:
mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->lower<=clock endrun ->
w2n msg+176<=w2n packet ->88<=w2n bs ->w2n(block_key_address bs)<=w2n log ->w2n log<=w2n buf ->
w2n buf<=w2n tx ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
outer_seed head bs tab ->message_tables_owning head bs tx msg fence first X ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->G x /\L x) ->
(forall x y,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<clock y ->
I x ->I y) ->
band_frame head endrun bs tab log buf /\rows_at_base endrun bs(band_end buf).
Proof.
intros Mh Run Time Fit Low Key Hi Bt After Addr Seed Tables Ready Step.
assert(Prefix:forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->I x).
{ intros x P;induction P as[|a b P IH On Iter];intros Again Lt.
- split;[exact(preserve_reservations_frame head (initial_frames head) bs tx msg fence first eq_refl X (seed_owned_runtime_tables head bs tx msg fence first X Tables))|intros u _;reflexivity].
- pose proof(evaluate_clock _ _ _ _ Iter)as T;change(clock b<=clock a-1)in T.
exact(Step a b P On Iter Again Lt(IH On ltac:(lia))). }
destruct(terminal_root_iteration head endrun ret (proj1 Mh) Run)as(x & mid & ep & fin & Pr & On & Lt & Frame & Epi & Root & End).
destruct(Ready x Pr On ltac:(lia))as(Gx & Live).
destruct(Prefix x Pr On ltac:(lia))as(Rt & Words).
pose proof(path_mapped _ _ _ _ Mh(buffer_prefix_reached head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact Mx).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply beacon_live_frame;[exact Frame|exact Live]).
assert(Rm:runtime_tables_owning mid bs tx msg fence first X)by exact(preserve_reservations_frame x mid bs tx msg fence first Frame X Rt).
assert(Km:band_frame head mid bs tab log buf)by(change(band_frame head (state_frame mid)bs tab log buf);rewrite Frame;exact Words).
pose proof(band_outer _ _ _ _ _ _ Seed Km)as Em.
pose proof Em as(_ & _ & Td & Tk).
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep M Gm Lm Fit ltac:(lia) After ltac:(lia) Addr Epi)as((_ & Pres) & _ & _ & _ & Pass).
assert(Order:w2n tx<=w2n packet+96)by(destruct Rt as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Gap & _);lia).
pose proof(journal_band_frame mid ep bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) X tab buf
Lm (proj2(proj1(proj2 Gm))) Order Low Key Hi Bt Em Rm Pass)as K.
assert(Mem:memory endrun=memory ep)by exact(eq_trans(f_equal (@memory _ _)End)(root_restore_memory ep fin Root)).
split.
- intros u H;rewrite Mem,(K u H);exact(Km u H).
- exact(band_final_rows ep endrun bs tx msg fence first _ buf (Pres X Rm) Mem).
Qed.
End Driver.
End QcYk.

Module QcYl.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAI QT Q0j QaK Qbgr QaL QbAt QaR Qai Qbgq QfA Qaf Q9M QJ Qcn QeO Qaa QN QG QSY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import panLang.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Lemma band_head_words input ctxt s0 k lower sys after tailfin launch launched child head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start body sys ->reached body sys process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->reached process_launch_tail launch driver head ->
lower<=clock launch ->
exists post,evaluate(preparation,after)=(None,post) /\reached process_child_tail after prepared post /\
lower<=clock post /\(forall a,w2n a<scratchStart ->memory head a=memory post a).
Proof.
intros D start U P Root At Run Visit Call Active Quiet Head Time.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Cs.
pose proof(path_code _ _ Cs _ _ At)as Ca.
destruct(driver_requires_prepared after head Ca(reached_trans _ _ _ _ _ _ Visit Head))as(x & Site).
destruct(reached_prepared_normal after x Ca Site)as(post & E).
assert(R:reached process_child_tail after prepared post).
{ change(reached(Seq panLang.Skip(Seq preparation prepared))after prepared post).
eapply reached_child;[|apply seq_right_run;exact E].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
change(evaluate(Seq panLang.Skip(Seq preparation prepared),after)=(Some(panSem.Return(ValWord child)),tailfin))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
change(evaluate(Seq preparation prepared,after)=(Some(panSem.Return(ValWord child)),tailfin))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,E in Run.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ (reached_root prepared post) Run)
as(u & z & Path & V & _ & Actual).
assert(u=launch)by exact(unique_system_launch sys u launch Cs (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ R V))(reached_trans _ _ _ _ _ _ At Visit)).
subst u.
assert(Un:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p y f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p y f args prog0 ls sh C0 S0 A0 E0 ltac:(lia) Arenas)).
assert(Pn:saved_pair_words QG.entry_call start(lower+1))
by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Root At)as G.
assert(T:lower<=clock post)by(pose proof(reached_clock _ _ _ _ V);lia).
destruct(snapshot_older_words input ctxt s0 k lower post launch D Un Pn(reached_trans _ _ _ _ _ _ G R) T Path)as(_ & Words).
destruct(launch_driver_older_words input ctxt s0 k lower launch launched child D Un Pn(reached_trans _ _ _ _ _ _ G Visit) Time Active Call)
as(en & mid & rv & h & last & out & Entry & In & Init & H & From & Drive & End & Saved).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as L.
assert(h=head)by exact(unique_system_driver sys h head Cs(reached_trans _ _ _ _ _ _ L H)(reached_trans _ _ _ _ _ _ L Head)).
subst h;exists post;split;[exact E|split;[exact R|split;[exact T|]]].
intros a A;exact(eq_trans(Saved Quiet a A)(Words a A)).
Qed.
End QcYl.

Module QcYm.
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
Import QbMh QaUS Qaq1 Qa3 QY QZ QbL QaQ QN Qar QaJ Qok QauU QbV Qae.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition band_handoff {F}(s:state 64 F)bs buf:=
forall t:state 64 F,(forall x,w2n x<scratchStart ->memory t x=memory s x) ->rows_at_base t bs(band_end buf).

Lemma runtime_band_handoff {F}(s:state 64 F)bs tx msg fence first owns buf:
runtime_tables_owning s bs tx msg fence first(band_owns owns bs buf) ->band_handoff s bs buf.
Proof.
intros(h & os & fs & ws & _ & _ & Lim & Bf & Tf & Fm & Mf & Top & _ & _ & O & _ & _ & G & _)
t Mem hp items B Ready q I b n Seg.
change(w2n heap_limit)with scratchStart in Lim.
assert(Same:forall spec,List.In spec(block_rows++[account_index_table]) ->gas_cell t bs(record_offset spec)=gas_cell s bs(record_offset spec)).
{ intros spec J;pose proof(block_record_offsets spec J).
unfold gas_cell;apply Mem;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
destruct(aligned_rows s t bs _ _ _ Same B O q I)as(r & Ir & E).
assert(J:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
destruct(proj1 G r J)as(R & Apart).
assert(Hi:w2n(table_address r)+88<=w2n heap_limit).
{ destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((HR & NR & OR) & _) & _);lia. }
assert(q=r).
{ rewrite <-(read_reusable_instance t hp q(fresh_instance_is_reusable t hp q(Ready q I))),<-E.
rewrite(read_instance_older_words s t 0 heap_limit(table_address r)ltac:(lia) Hi).
- exact(read_reusable_instance s h r R).
- intros x _ L;change(w2n heap_limit)with scratchStart in L;apply Mem;lia. }
subst q;exact(Apart _ _ b n (or_intror(conj eq_refl eq_refl)) Seg).
Qed.
End QcYm.

Module QcYn.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaE2 QcYl QcYm Q6F Qaq1 QT QZ QaK QaR Qai QfA QJ Qac Qcn QeO QN QG Qaz Qok.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import panLang.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem band_driver_split input ctxt s0 k lower sys after tailfin launch launched child head endrun bs tab log buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start body sys ->reached body sys process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->reached process_launch_tail launch driver head ->
lower<=clock launch ->state_frame tailfin=state_frame endrun ->
w2n(block_key_address bs)<=w2n buf ->w2n buf<=scratchStart ->outer_seed after bs tab ->
(forall post,evaluate(preparation,after)=(None,post) ->
lower<=clock post ->band_frame after post bs tab log buf /\band_handoff post bs buf) ->
(outer_seed head bs tab ->rows_at_base head bs(band_end buf) ->
band_frame head endrun bs tab log buf /\rows_at_base endrun bs(band_end buf)) ->
band_frame after tailfin bs tab log buf /\rows_at_base tailfin bs(band_end buf).
Proof.
intros D start U P Root At Run Visit Call Active Quiet Head Time Back Key Hi Seed Prep Drive.
destruct(band_head_words input ctxt s0 k lower sys after tailfin launch launched child head
D U P Root At Run Visit Call Active Quiet Head Time)as(post & E & R & T & Keep).
destruct(Prep post E T)as(K & S).
assert(H:band_frame after head bs tab log buf).
{ apply(band_frame_trans after post head bs tab log buf K).
destruct Seed as(_ & _ & Bt & Tk).
intros x W;apply Keep;destruct W as[A|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt buf);lia);lia. }
pose proof(S head Keep)as Snap.
destruct(Drive (band_outer _ _ _ _ _ _ Seed H) Snap)as(End & Rows).
change(band_frame after (state_frame tailfin)bs tab log buf /\rows_at_base(state_frame tailfin)bs(band_end buf)).
rewrite Back;exact(conj(band_frame_trans after head endrun bs tab log buf H End)Rows).
Qed.
End QcYn.

Module Qcpj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa5k Qdu QqC QbN Qb7 QT Qah QU Qav Qak QaD QabI QQ QHX Qtn Qai Qbd QJ QaY Qsq Qac QaP Qe8 QqR Qbx Qq4 QN QG Qaz QaJ QdO QiX Qad QcU QaS QXZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent guest_table.
Import lemmas.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Theorem band_lookup_origin input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
exists st last rv target tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
has_word st(strlit "addr")target /\w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables st bs pl rows n bo arr tx log builder /\
has_word sys(strlit "target")target /\heap_ptr_at sys tx /\(112<=w2n tx ->block_prefix_frame sys st tx) /\
(exists ct lim,code_row_at st tx ct lim /\w2n tx+72<=w2n ct /\allocated_through(w2n lim)(globals st)) /\
exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]. }
destruct(returning_system_first_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0049.QqR.confined_first_rows start sys mid mark after target M (declaration_base _ _ _ D) At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto) ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr. }
destruct(second_mark_reached_lookup _ _ after result owner tab target value AfterAt (proj1 Ma) Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Entry;exact Ma).
assert(Gs:active_block_transaction_tables second bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(mark_active_address second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia) SecondAddr Second)as(Post & Keep).
assert(AddrS:has_word st(strlit "addr")target).
{ destruct(returning_local_call second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact SecondAddr. }
pose proof(reached_return_time _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.

assert(SecondOwner:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner)).
{ change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner));now rewrite Entry. }
assert(SecondHeap:heap_ptr_at second hp).
{ change(heap_ptr_at(state_frame second)hp);now rewrite Entry. }
pose proof(two_marks_older_block_words start sys mid mark after second st target lower owner hp M
(declaration_base _ _ _ D) At Fresh Frame Addr Mark Entry SecondAddr Second SecondOwner SecondHeap
U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as Old.
pose proof SecondOwner as Ts2;pose proof SecondHeap as Hp2.
destruct(Later code_row ltac:(cbn[tx_rows List.tl List.In];tauto) ltac:(change(48<=72);lia))as(ct & limit & Row & Gap & Bound).
assert(TsS:FLOOKUP(globals st)(strlit "ts")=Some(ValWord owner)).
{ rewrite(run_keeps_key (strlit "ts") setter_member (proj1(block_read_keys _ (or_introl eq_refl))) (mark_read_call 8 "addr",second) (proj1 Ms) eq_refl _ _ Second);exact Ts2. }
assert(Rs:stored_record_table st owner ct limit code_row).
{ apply(live_mark_keeps_later_row second st owner hp src frontier ct limit 20 24 code_row "addr" target);try assumption;try lia.
all:first [change(48<=72);lia|unfold table_key_width;lia|change(leaf_table_slot(state_frame second)owner 8 src);rewrite Entry;exact Src|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Entry;exact Live|change(stored_record_table(state_frame second)owner ct limit code_row);rewrite Entry;exact Row]. }
assert(Credit:allocated_through(w2n limit)(globals st)).
{ apply(mark_heap_credit (w2n limit) _ (proj1 mark_heap_checks) second st _ Ms ltac:(exists hp;split;[exact Hp2|lia]) Second Logic.I). }
exists st,last,rv,target,tx,log,builder;split;[exact St|split;[exact Read|split;[exact Enough|]]].
split;[exact AddrS|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Post|]]]]].
pose proof Gs as(h0 & os & fs & _ & _ & _ & _ & _ & _ & T0 & _).
rewrite SecondOwner in T0;injection T0 as <-.
split;[exact Target|split;[exact(proj1 Old)|split;[exact(proj2 Old)|split]]].
- exists ct,limit;split;[exact(conj TsS Rs)|split;[lia|exact Credit]].
- exists result;exact(conj Final Cont).
Qed.
End Qcpj.

Module QdvU.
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
Import QbI Q6F Qaq1 Qa3 QY QT QU QZ QQ Qa2 QbL QfO QN Qam Qar QeS Qaz QaJ Qok QauU Qad Qbe QbV Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Theorem read_set_band {F}(s t:state 64 F)hp (owns:word 64->N->Prop) bs tab log buf pre r key value ret:
List.Forall2(represents_block_row s bs)block_rows pre ->
represents_block_row s bs account_index_table r ->
instance_group s hp owns(pre++[r]) ->List.NoDup(map table_address(pre++[r])) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
owns bs 80 ->outer_seed s bs tab ->rows_at_base s bs(band_end buf) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n hp ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,owns b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
band_frame s t bs tab log buf /\rows_at_base t bs(band_end buf).
Proof.
intros Pre R Gr ND Bounds Bs Seed R0 Key Log End Query Fit Ptr Al Hi M T K V Run.
pose proof Seed as(Slot & _ & Bt & Tk).
destruct(Bounds _ _ Bs)as(L & _ & H).
pose proof(w2n_lt hp)as Cap.
pose proof(band_end_exact buf ltac:(lia))as Eq.
assert(Bind:List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])(pre++[r])).
{ apply List.Forall2_app;[exact Pre|constructor;[exact R|constructor]]. }
pose proof(R0 hp _ Bind(fun q I=>proj1(proj1 Gr q I)))as Gap.
set(X:=with_receipt_region owns (block_key_address bs)(band_end buf)).
assert(Bx:forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|[-> ->]];[exact(Bounds b n O)|unfold receipt_region_size;lia]. }
destruct(set_group_member s t hp X pre r [] key value ret
(extend_receipt_group s hp _ _ _ _ Gr Gap) ND Bx
ltac:(intros a Q;destruct(Query a Q)as(b & n & O & C);exists b,n;split;[left;left;exact O|exact C])
Fit Ptr Al Hi M T K V Run)as(top & arrays & _ & _ & _ & Gt & Keep).
split.
- intros a [Inside|[Handle|Root]].
+ apply(Keep (block_key_address bs)(receipt_region_size (block_key_address bs)(band_end buf)));
[left;right;auto|unfold contained_word,receipt_region_size;lia].
+ subst a;apply(Keep bs 80);[left;left;exact Bs|unfold contained_word;rewrite frame_slot_offset by lia;lia].
+ destruct(row_binding_member s bs block_rows pre (Build_record_table 32 20 24 32)
Pre ltac:(right;right;right;left;reflexivity))as(l & q & u & P & ((_ & Q) & _)).
change(gas_cell s bs 32=Word(table_address q))in Q.
rewrite Slot in Q;injection Q as A.
subst a;apply(Keep tab 88).
* right;exists q;split;[rewrite P,List.app_nil_r;apply in_elt|left;auto].
* unfold contained_word;rewrite frame_slot_offset by lia;lia.
- assert(Same:forall spec,List.In spec(block_rows++[account_index_table]) ->gas_cell t bs(record_offset spec)=gas_cell s bs(record_offset spec)).
{ intros spec In;pose proof(block_record_offsets spec In)as O.
unfold gas_cell;apply(Keep bs 80);[left;left;exact Bs|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros h xs BindT Ready q I c k Seg.
destruct(aligned_rows s t bs _ xs _ Same BindT Bind q I)as(i & Ii & Ai).
assert(Member:exists m,List.In m(pre++[replace_arrays r arrays]) /\table_address m=table_address q).
{ apply in_app_or in Ii as[Ip|[<-|[]]].
- exists i;split;[apply in_or_app;left;exact Ip|exact Ai].
- exists(replace_arrays r arrays);split;[apply in_or_app;right;left;reflexivity|exact Ai]. }
destruct Member as(m & Im & Am).
destruct(proj1 Gt m Im)as(Rm & Apart).
assert(E:q=m)by exact(reusable_address_unique t h top q m(fresh_instance_is_reusable t h q(Ready q I))
(fresh_instance_is_reusable t top m Rm)(eq_sym Am)).
subst q;exact(Apart _ _ c k(or_intror(conj eq_refl eq_refl))Seg).
Qed.
End QdvU.

Module QdvV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbN QdvU Q6F Qaq1 Qa3 QT QU Qj3 QbU QQ QoA Qa2 Qbd Qac QN Qar Qaz Qok Qad Qbe.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Lemma band_mark_read {F}(s t:state 64 F) bs pl rows n bo arr tx ownerLog builder addr ret tab log buf:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx ownerLog builder ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
outer_seed s bs tab ->rows_at_base s bs(band_end buf) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
active_block_transaction_tables t bs pl rows n bo arr tx ownerLog builder /\
band_frame s t bs tab log buf /\rows_at_base t bs(band_end buf).
Proof.
intros M G Low High Addr Run Seed R0 Key Log End.
split;[exact(proj1(mark_active_block_read s t bs pl rows n bo arr tx ownerLog builder addr ret M G Low High Addr Run))|].
destruct G as(hp & old & fresh & H & Al & Max & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre & tail & Pre & Last & ->).
inversion Last as[|spec r sl ol Br Bnil];subst.
inversion Bnil;subst.
destruct(returning_block_mark s t bs (table_address r) ret (proj1 M) Bs (proj1 Br) Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
set(X:=plus_tx_record(withdrawal_block_regions bs pl rows n ownerLog bo arr builder tx)tx).
assert(Sub:instance_group s hp X (pre++[r])).
{ split.
- intros q I;exact(proj1 Gr q(in_or_app _ _ _(or_introl I))).
- intros q p I J;exact(proj2 Gr q p(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
assert(Bx:X bs 80)by(left;left;auto).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(proj1(proj2 Br))as W;change(table_bytes r=20)in W.
assert(Call:forall x:state 64 F,state_frame x=state_frame s ->
has_word x(strlit "t")(table_address r) ->has_word x(strlit "key")addr ->has_word x(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,x)=(Some(panSem.Return rv),fin) ->
band_frame x fin bs tab log buf /\rows_at_base fin bs(band_end buf)).
{ intros x E A B C D.
refine(read_set_band x fin hp X bs tab log buf pre r addr (n2w 1) rv _ _ _ Unique Bounds Bx _ _ Key Log ltac:(lia)
_ ltac:(rewrite W;lia) _ Al Max _ A B C D).
- change(List.Forall2(represents_block_row(state_frame x)bs)block_rows pre);rewrite E;exact Pre.
- change(represents_block_row(state_frame x)bs account_index_table r);rewrite E;exact Br.
- change(instance_group(state_frame x)hp X (pre++[r]));rewrite E;exact Sub.
- change(outer_seed(state_frame x)bs tab);rewrite E;exact Seed.
- change(rows_at_base(state_frame x)bs(band_end buf));rewrite E;exact R0.
- rewrite W;exact(preblock_query_covered bs pl rows n ownerLog bo arr builder tx addr 20 Low High Fit).
- change(heap_ptr_at(state_frame x)hp);rewrite E;exact H.
- change(mapped(state_frame x));rewrite E;exact M. }
destruct(Call en Entry T K V Body)as(Fr & R).
split.
- intros a P;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Fr a P).
- change(rows_at_base(state_frame t)bs(band_end buf));rewrite Exit;exact R.
Qed.
End QdvV.

Module QdvW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbN Qbi3 Q6F Qaq1 Qb7 Qa3 Qb8 Qap QZ QbU Qak QQ Qcc Qai Qbd Qaf QJ QN Qam Qar QG Qaz Qok QaX Qcr Qbe Qe4 Qfk.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
 
Theorem band_witness input ctxt s0 k en last lower bs pl rows n bo arr tx ownerLog builder buf tab log nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx ownerLog builder ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
outer_seed en bs tab ->rows_at_base en bs(band_end buf) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_frame en last bs tab log buf /\rows_at_base last bs(band_end buf).
Proof.
intros D start At Nib lo L U P Inv Run Time Seed R0 Key Log Btx.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct Inv as(hp & os & fs & Hp & Al & Hi & BsFit & TxFit & Bg & Tg & Br & Tr & ND & Gr & Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(w2n_lt hp)as Cap.
split.
- destruct Seed as(_ & _ & Bt & Tk).
intros x P0;apply Old;destruct P0 as[A|[-> | -> ]];try rewrite frame_slot_offset by lia;lia.
- set(X:=plus_tx_record(withdrawal_block_regions bs pl rows n ownerLog bo arr builder tx)tx).
assert(Prefix:X(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
assert(Gt:instance_group last hp X (os++fs)).
{ apply(group_data_frame en last hp hp X _ Gr (N.le_refl _) Dom Byte).
intros r b len x I S Cell.
destruct(proj1 Gr r I)as((V & Wd & Wide & Live) & Apart).
destruct(table_contents_segments en hp _ _ _ _ Live V Wide _ _ S)as(Lb & Min & End).
pose proof(Apart _ _ _ _ Prefix S)as Clear;unfold segment_apart in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
unfold contained_word in Cell;apply Old;lia. }
refine(rows_transfer_same_old en last hp hp bs _ os Br _ (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))
(fun r I=>proj1(proj1 Gt r(in_or_app _ _ _(or_introl I)))) R0).
apply(transfer_table_bindings en last bs _ _ 80 ltac:(lia));[|split;[exact Dom|]|exact Br].
+ intros row Ir;apply in_app_or in Ir as[Ir|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Ir)|reflexivity].
+ intros x Cx;apply Old;unfold contained_word in Cx;lia.
Qed.
End QdvW.
