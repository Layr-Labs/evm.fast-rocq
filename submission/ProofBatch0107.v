From Candidate Require Import ProofBatch0094 ProofBatch0096 ProofBatch0097 ProofBatch0098 ProofBatch0095 ProofBatch0089 ProofBatch0054 ProofBatch0084 ProofBatch0009 ProofBatch0000 ProofBatch0070 ProofBatch0058 ProofBatch0066 ProofBatch0035 ProofBatch0022 ProofBatch0018 ProofBatch0036 ProofBatch0001 ProofBatch0057 ProofBatch0055 ProofBatch0045 ProofBatch0023 ProofBatch0042 ProofBatch0024 ProofBatch0014 ProofBatch0005 ProofBatch0015 ProofBatch0092 ProofBatch0004 ProofBatch0083 ProofBatch0027 ProofBatch0037 ProofBatch0046 ProofBatch0082 ProofBatch0056 ProofBatch0099 ProofBatch0075 ProofBatch0016 ProofBatch0006 ProofBatch0062 ProofBatch0033 ProofBatch0080 ProofBatch0106 ProofBatch0076 ProofBatch0003 ProofBatch0007 ProofBatch0008 ProofBatch0011 ProofBatch0026 ProofBatch0013 ProofBatch0086 ProofBatch0012 ProofBatch0073 ProofBatch0072 ProofBatch0079 ProofBatch0105 ProofBatch0019 ProofBatch0067 ProofBatch0100 ProofBatch0047 ProofBatch0043 ProofBatch0028 ProofBatch0061 ProofBatch0091 ProofBatch0041 ProofBatch0063 ProofBatch0078 ProofBatch0093 ProofBatch0090 ProofBatch0077 ProofBatch0081 ProofBatch0071 ProofBatch0103 ProofBatch0085 ProofBatch0044 ProofBatch0051 ProofBatch0088 ProofBatch0064 ProofBatch0059 ProofBatch0060 ProofBatch0065 ProofBatch0101 ProofBatch0074 ProofBatch0052 ProofBatch0102 ProofBatch0038 ProofBatch0039 ProofBatch0030 ProofBatch0034 ProofBatch0104.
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
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module QcVg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QUZ Q7v Qb4q Q9L QQs Qak4 QaLj QbkY Q89 QaWt Qatd QaJw QUC QaDU Q5O Qaur QaTO Q46 QaoB QrK Qas QCJ QY QT Qkz QYD QRm Qdm Qap Qaq Qb5 Qbu QaK Qjf Qcq Qak QaE QbC Qs5 Qef Qku QQ Qa6 QeT Qab Qai Qan QJ Qac Qag Qaa QN QG QwA Qao Qajw Qay Qa8.
Import Qbt QZ Qa4.
Import QYc QPS.
Import QaqZ.
Import Qlo QfD QKV.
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



Import QaUO QacC Qbl QqL QmN QyP Qea QaaO.
Definition getter_start f:=(launch_bnd f &&negb(member_name setup_writers f)) ||create_rd f ||
bool_decide(f=strlit "extend_memory").
Definition before_creation_getter:=before_mark account_mark(creation_body false).
Lemma getter_start_checked:
checked_extra_effects (fun _=>false)(effect_function getter_start 5)before_creation_getter=true.
Proof. vm_compute;reflexivity. Qed.

Lemma creation_getter_context (start h pre:S) r ev rec watch:
code start=guest_table ->
reached QG.entry_call start
(creation_body false)h ->
mapped h ->state_frame h=state_frame s ->
evaluate(before_creation_getter,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Live ev rec watch pre /\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed.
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
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
refine(checked_record_boundary s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h pre _ _ (fun _=>false) _ r
getter_start_checked _ Mh _ _ InitH Run Flow).
- intros f B;unfold getter_start in B;rewrite !orb_true_iff in B.
destruct B as[[Core|Rd]|Ex].
+ left;apply andb_true_iff in Core;exact(proj1 Core).
+ right;left;unfold create_rd in Rd;rewrite !orb_true_iff in Rd;
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity.
+ apply bool_decide_spec in Ex;subst f;left;reflexivity.
- intros site f args B [W|Bad] Here x p ls rt v z Visit (I0 & Rx) Enter Body Good;[|discriminate Bad].
assert(Name:f=strlit "extend_memory").
{ unfold getter_start in B;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R].
- unfold create_rd in R;rewrite !orb_true_iff in R;
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W.
- now apply bool_decide_spec in R. }
subst f.
{ destruct(reached_cut_call account_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(record_trans s x z rec Rx);exact(record_extend start x z site' ev rec args p ls rt v
M0 Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
M0 Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

- intros q Bad;discriminate Bad.
Qed.
End Loss.
End QcVg.

Module QcVh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa0B QKV QbnJ Qbk0 QbRW QbRT QYc QaUO QbD2 QbkZ QbAe QaqX QRO QQs Qak4 Q89 QaqZ QavA QiY QUC Qa29 QbnI Qaur Q46 QrK Q9X Qas QY QYz QT Qah QU Qkz Qav QfD Qdm Qap QaT QZ Qaq Qaj QaK Qcq Qak QaE Qi5 Qlo Qavc QbT QPS QbC Qku QQ Qa6 QeT QJI Qab Qai Qan QJ Qac Qaa Qij QN QG QhI Qao Qay.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbSm Qbdc.
Import QaL Qag Qa8 QcVf QcVg Qa1S QacC QaqX QaqZ QaUO QNg Qbu QTu QKV Q7v.
Definition creation_account_node:=DecCall(strlit "a")One(strlit "get_account")[from_target](ca_node false).
Lemma creation_getter_path {F} target (x:state 64 F) body h:
caller_path account_mark target x body h ->
prefix_target (fun p=>create_mark p ||account_mark p) [] body=Some target ->
create_mark target=false ->
caller_path account_mark (before_mark create_mark target) x (before_mark create_mark body) h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target create_mark account_mark orb]in Test.
cbn[before_mark create_mark];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target create_mark account_mark orb]in Test.
destruct(_ && _)%bool in Test;[|discriminate].
cbn[before_mark create_mark];eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(create_mark(DecCall k sh f args q))eqn:C;[injection Test as <-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.

Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem creation_getter_site input ctxt s0 k sys h ev rec lower kb:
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
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->

placed_frame_buffer s ev ->guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
forall x p ls rt val z,caller_path account_mark creation_account_node x(creation_body false)h ->
QJ.entry_call x(strlit "get_account")[from_target]p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec (ev+n2w 112)%w z /\(forall q,w2n rec<=w2n q ->memory z q=memory x q).
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack
Buffer Arena Init x p ls rt val z Path Enter Run.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa8.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(before_mark_frame _ _ _ _ _ Path)as(y & Eval & Same).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(creation_getter_context s bs pl rows n bo arr tx log buf address msg fence first lo start h y None ev rec a
(proj1 M0)(reached_trans _ _ _ _ _ _ Sys Handler) Mh E Eval Logic.I Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed)
as(L & _).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x
Fr Gap Cls Before After (f_equal (@memory_globals _) (eq_sym Same))(f_equal (@memaddrs 64 _)(eq_sym Same))(f_equal (@be 64 _)(eq_sym Same)) L)as Lx.
pose proof(creation_getter_path _ _ _ _ Path eq_refl eq_refl)as Cut.
split.
- refine(proj1(readable_create_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Cls
(before_mark create_mark creation_account_node) [from_target] x p ls rt val z (conj eq_refl eq_refl)(cut_path_reaches _ _ _ _ _ Cut)Lx _ Enter Run)).
exact(proj2(proj2(proj2(proj1(proj1 Lx))))).
- refine(creation_getter_high s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Cls
(before_mark create_mark creation_account_node) [from_target] x p ls rt val z (conj eq_refl eq_refl)(cut_path_reaches _ _ _ _ _ Cut)Lx _ Enter Run).
exact(proj2(proj2(proj2(proj1(proj1 Lx))))).
Qed.
End Loss.
End QcVh.

Module QdpG.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Local Opaque evaluate guest_table.

Import Qdf.
Definition creation_base (second:bool):exp 64:=
Op Add (panLang.Const(n2w 12000)::(if second then
[Panop Mul [panLang.Const(n2w 6);Var Local(strlit "w")];Panop Mul [panLang.Const(n2w 2);Var Local(strlit "w")]]
else [Panop Mul [panLang.Const(n2w 2);Var Local(strlit "w")]])).
Lemma creation_base_bound {F}(s:state 64 F) second w v:
has_word s(strlit "w")w ->w2n w<=576460752303423487 ->eval s(creation_base second)=Some v ->
exists fee,v=ValWord fee /\12000<=w2n fee.
Proof.
intros W Limit E;destruct second;cbn [creation_base eval extra.OPT_MMAP] in E;rewrite W in E.
- change(Some(ValWord(n2w 12000+(n2w 6*w+(n2w 2*w+n2w 0)))%w)=Some v)in E.
injection E as <-;eexists;split;[reflexivity|].
rewrite(proj1 WORD_ADD_0);unfold word_add,word_mul;rewrite !w2n_n2w.
change(12000<=(12000+((6*w2n w)mod 18446744073709551616+(2*w2n w)mod 18446744073709551616)mod 18446744073709551616)mod 18446744073709551616).
rewrite !N.mod_small by lia;lia.
- change(Some(ValWord(n2w 12000+(n2w 2*w+n2w 0))%w)=Some v)in E.
injection E as <-;eexists;split;[reflexivity|].
rewrite(proj1 WORD_ADD_0);unfold word_add,word_mul;rewrite !w2n_n2w.
change(12000<=(12000+(2*w2n w)mod 18446744073709551616)mod 18446744073709551616).
rewrite !N.mod_small by lia;lia.
Qed.
End QdpG.

Module Qb5a.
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
Import QpE QbP Qf8 Q1A QdpG QbEi QbGb QbhV QRg QbPF QY QT QU QhS Qaq QaK Qdf Q8N QPS QaL QQ Qab QaN QJ Qag Qaa QN QaF QbD QhV.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_cost_mark(p:prog 64):bool:=
match p with
|Seq (panLang.Call _ f _) _ =>bool_decide(f=strlit "extend_memory")
|DecCall k _ _ _ _ =>bool_decide(k=strlit "salt")
|_=>false end.

Definition charge_stop (early:bool):prog 64->bool:=if early then after_cost_mark else create_mark.
Definition creation_charge second (tail:prog 64):=
DecCall(strlit "cost")One(strlit "add_sat")[creation_base second;RField 0(fee_local "x")]
(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "cost"])tail).
Lemma creation_charge_credit {F} early target (s site:state 64 F) ev second w tail:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "w")w ->w2n w<=576460752303423487 ->
caller_path (charge_stop early) target site (creation_charge second tail) s ->
exists next,caller_path (charge_stop early) target site tail next /\
reached (creation_charge second tail) s tail next /\active_child next ev /\spendable next ev+12000<=spendable s ev.
Proof.
intros M Fr Act A Limit Path.
pose proof(proj1 M)as C.
unfold creation_charge in Path.
destruct(reserve_binding_path (charge_stop early) target site s (strlit "cost") One (strlit "add_sat")
[creation_base second;RField 0 (fee_local "x")] (Seq (panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "cost"]) tail)
ltac:(destruct early;reflexivity) Path)as(pc & ls & rt & val & mid & (vs & Args & D & _) & Call & More & Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(arithmetic_functions_sound 1 _ Check _ _ _ _ D (set_locals ls (dec_clock s)) _ _ C Call)as Frame.
unfold memory_globals in Frame;injection Frame as Mem Gl.
cbn [OPT_MMAP] in Args;
destruct(eval s(creation_base second))as[v|]eqn:Base;[|discriminate Args].
destruct(creation_base_bound s second w v A Limit Base)as(access & -> & Lower).
destruct(eval s (RField 0 (fee_local "x"))) as [memory_cost|];[|discriminate Args];injection Args as <-.
assert (Found:FLOOKUP guest_table (strlit "add_sat")=Some ([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct (_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct (sat_lower entry mid access val ltac:(unfold has_word;change (FLOOKUP ((FEMPTY |+ (strlit "a",ValWord access)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord access));rewrite !FLOOKUP_UPDATE;reflexivity) Call) as (fee & -> & Bound) end.
set (entry:=set_var (strlit "cost") (ValWord fee) (set_locals (locals s) mid)) in *.

destruct(caller_path_seq_inv _ _ _ _ _ _ More ltac:(destruct early;reflexivity))as(next & Charge & Rest).
destruct(source_work_total statement_steps (panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "cost"]) entry)as(j & W).
destruct(discard_returned_grade entry next _ _ j Charge W)as(args & sub & ls & sh & rv & paid & grade & V & Look & Pay & _ & -> & _).
assert (Need:has_word entry (strlit "cost") fee) by (unfold has_word,entry;cbn [set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

cbn [fee_local eval extra.OPT_MMAP] in V;rewrite Need in V;injection V as <-.
pose proof(evaluate_code_invariant _ _ _ _ Call) as Cm;change (code mid=code s) in Cm.
change (code entry) with (code mid) in Look;rewrite Cm,C,literal_charge_lookup in Look;injection Look as <- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
assert(E:active_child mid ev)by(unfold active_child;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in * end.
split.
- destruct(regular_slot_defined _ _ _ Pay)as(e & before & Ptr & _ & Read).
change(active_child mid e)in Ptr;unfold active_child in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
destruct(charge_spent_counter debit paid ev before fee rv E eq_refl Read Pay)as(_ & _ & _ & Gp).
change(active_child paid ev);unfold active_child;rewrite Gp;exact E.
- change(spendable paid ev+12000<=spendable s ev).
apply N.le_trans with (spendable paid ev+w2n fee);[lia|].
rewrite(charge_spendable debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,QbD.cell_nat,gas_cell.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.

Definition creation_words second (tail:prog 64):=
DecCall(strlit "w")One(strlit "words_of")[fee_local "n"](creation_charge second tail).
Lemma creation_words_credit {F} early target (s site:state 64 F) ev second tail:
mapped s ->frame_record ev ->active_child s ev ->
caller_path (charge_stop early) target site (creation_words second tail) s ->
exists next,caller_path (charge_stop early) target site tail next /\
reached (creation_words second tail) s tail next /\active_child next ev /\spendable next ev+12000<=spendable s ev.
Proof.
intros M Fr Act Path.
unfold creation_words in Path.
destruct(reserve_binding_path (charge_stop early) target site s (strlit "w") One(strlit "words_of")
[fee_local "n"](creation_charge second tail)ltac:(destruct early;reflexivity) Path)as(pc & ls & rt & val & mid & (vs & Args & D & _) & Call & More & Visit).
rewrite(proj1 M)in D.
pose proof(arithmetic_read_env (strlit "words_of") eq_refl _ _ _ _ D (set_locals ls(dec_clock s)) mid _ (proj1 M) Call) as Read.
assert(Fn:FLOOKUP guest_table(strlit "words_of")=Some([(strlit "n",One)],(function_body guestFn_words_of,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn D)as(n & -> & Arg & ->).
destruct(words_length (set_locals ls(dec_clock s)) mid n val (proj1 M) Arg Call)as(w & -> & _ & Limit).
set(a:=set_var(strlit "w")(ValWord w)(set_locals(locals s)mid))in *.
assert(W:has_word a(strlit "w")w)by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(memory_globals a=memory_globals s)in Read.
assert(E:active_child a ev)by(unfold active_child;rewrite(f_equal snd Read:globals a=globals s);exact Act).
destruct(creation_charge_credit early target a site ev second w tail (path_mapped _ _ _ _ M Visit) Fr E W Limit More)as(next & Rest & Hit & On & Debit).
exists next;refine(conj Rest(conj(reached_trans _ _ _ _ _ _ Visit Hit)(conj On _))).
unfold spendable,QbD.cell_nat,gas_cell in Debit;rewrite(f_equal fst Read:memory a=memory s)in Debit;exact Debit.
Qed.
End Qb5a.

Module QbnV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QacC QU Q0j Qhx QPS QaL QQ QbO Qab QJ QN Qad QNg Qae.
Import QaqZ QaLk QcAo Qm6 QTu QaUO Qac Qbu.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import Qb5a.
Import QiK QbX4 QaUK Qbto QY QT QmG QkN Qvv QZ Qaq QaK QkO QQ Qab QhH Qac QN QbD QhV QeK.
Import Qaa Qbl Qaab Qag QbmE QbX5.
Definition price_operand f:=bool_decide(f=strlit "stack_pop") || arithmetic_reader 5 f.
Lemma price_operands_credit root(start:S)ev:mapped start ->frame_record ev ->
forall f,price_operand f=true ->rel_call_at(credit_rel ev)root start f.
Proof.
intros M Fr f B;apply orb_true_iff in B as[Eq|Ar].
- apply bool_decide_spec in Eq;subst f;exact(operand_credit root start ev (strlit "stack_pop") M Fr eq_refl).
- intros x args body ls rt z v (vs & Args & Look & _) At Body.
pose proof(proj1(path_mapped _ _ _ _ M At))as C;change(code x=guest_table)in C;rewrite C in Look.
pose proof(arithmetic_reader_sound 5 f Ar _ _ _ _ Look (set_locals ls(dec_clock x)) z _ C Body)as Read.
change(memory_globals z=memory_globals x)in Read.
change(credit_rel ev x z);unfold credit_rel,active_child,spendable,QbD.cell_nat,gas_cell.
rewrite(f_equal fst Read:memory z=memory x),(f_equal snd Read:globals z=globals x);intros;split;[assumption|reflexivity].
Qed.
Definition words_mark(p:prog 64):bool:=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "words_of")|_=>false end.
Definition price_node second:=match first_mark words_mark(creation_body second)with Some p=>p|_=>panLang.Skip end.
Definition price_tail second:=match price_node second with
|DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Import QbbI QaAe.
Definition before_price second:=before_mark(fun p=>after_cost_mark p ||words_mark p)(creation_body second).
Lemma price_shape second:
first_mark(fun p=>after_cost_mark p ||words_mark p)(creation_body second)=Some(price_node second) /\
words_mark(price_tail second)=false /\words_mark(price_node second)=true /\
price_node second=creation_words second(price_tail second).
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.

Theorem creation_charge_site (h u:S) second ev:
mapped h ->frame_record ev ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
active_child h ev ->
exists next,caller_path create_mark(creation_binding second)u(price_tail second)next /\
caller_path after_cost_mark(price_tail second)next(creation_body second)h /\
reached(creation_body second)h(price_tail second)next /\active_child next ev /\
spendable next ev+12000<=spendable h ev.
Proof.
intros M Fr P Pre;destruct(price_shape second)as(First & Different & Marked & Shape).
assert(Cut:prefix_target (fun p=>create_mark p ||after_cost_mark p) [] (creation_body second)=Some(price_tail second))
by(destruct second;reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ P Cut ltac:(destruct second;reflexivity))as(site & ToTail & Tail).
destruct(caller_path_split_gen after_cost_mark words_mark _ _ _ _ ToTail)as[L|(nd & x & _ & To & Rest)].
{ pose proof(caller_path_first _ _ _ _ _ L)as F;rewrite First in F;injection F as Eq;rewrite Eq in Marked;congruence. }
pose proof(caller_path_first _ _ _ _ _ To)as F;rewrite First in F;injection F as <-.
pose proof(cut_path_reaches _ _ _ _ _ To)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx.
assert(Check:prefix_gas (fun p=>after_cost_mark p ||words_mark p) price_operand (creation_body second)=true)
by(destruct second;vm_compute;reflexivity).
pose proof(prefix_rel_sound (credit_rel ev)(credit_refl ev)(credit_trans ev) _ _ _
(price_operands_credit (before_price second) h ev M Fr) _ _ _ _ _ To Check(reached_root _ h))as Seen.
change(credit_rel ev h x)in Seen;destruct(Seen Pre)as(Act & C).
rewrite Shape in Rest,R.
destruct(creation_words_credit true _ x site ev second _ Mx Fr Act Rest)as(next & More & Visit & E & Debit).
assert(Here:caller_path (charge_stop true)(price_tail second)next(price_tail second)next)
by(apply at_mark;destruct second;reflexivity).
pose proof(caller_path_deterministic _ _ _ _ _ _ More Here)as Eq;subst site.
exists next;refine(conj Tail(conj ToTail(conj(reached_trans _ _ _ _ _ _ R Visit)(conj E _)))).
exact(N.le_trans _ _ _ Debit C).
Qed.
End QbnV.

Module QdpH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QKV QbDZ QaVz Qjw Q7v QRO QQs Qak4 QiY Qa29 QrK QbSm Qas QY QT QU Qm6 Qfc QhB Qnw Qdm Qap QZ Qaq QaE Qi5 Qa6 Qgc Qai QJ Qac Qaa Qqy QN QG QbD QhV Qa8.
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

Theorem creation_getter_credit input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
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
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
observed_equal pre post ev rec /\gas_cell post ev 32=gas_cell pre ev 32 /\
spendable post ev=spendable pre ev.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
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
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ destruct Mode as[Mode|Mode].
- assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
exact(getter_value_high input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Run)as(_ & Lz & High).
exact High. }
assert(Watch:forall q,w2n rec<=w2n q ->(forall i,List.In i [144;152;216] ->q<>(ev+n2w i)%w) ->
memory post q=memory pre q).
{ intros q I Away;transitivity(memory x q);[exact(High q I)|exact(proj2(proj2(proj2 Frame))q Away)]. }
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
split.
- intros q (See & _);apply Watch.
+ destruct See as[(i & I & ->)|Hi];[rewrite frame_slot_offset by lia|];lia.
+ intros i I;apply separated_live_slot;[exact(observation_outside ev rec q Gap See)|exact Top|cbn in I;lia].
- assert(W:forall i,i=32 \/i=64 \/i=192 ->gas_cell post ev i=gas_cell pre ev i).
{ intros i I;apply Watch;[rewrite frame_slot_offset by lia;lia|].
intros j J Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
split;[apply W;auto|unfold spendable,cell_nat;rewrite !W by auto;reflexivity].
Qed.
End Loss.
End QdpH.

Module QdpI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import asm.
Import QaNs QanG Qasz QY QU QaI QaC Qaj QaK QIN QQ Qhj QbO QJ Qac QN QbD QhV Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.


Definition create_share:=Op asm.Sub [Var Local(strlit "gl");panLang.Shift ast.Lsr (Var Local(strlit "gl"))(panLang.Const(n2w 6))]:exp 64.
Definition create_debit:=panLang.Store(gas_addr(strlit "ev")64)
(Op asm.Sub [Var Local(strlit "gl");Var Local(strlit "create_gas")]).
Definition create_budget:=Dec(strlit "gl") One (gas_load(strlit "ev")64)
(Dec(strlit "create_gas") One create_share (Seq create_debit deploy_site)).



Theorem create_budget_split (s t:S) ev r:
mapped s ->active_child s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(create_budget,s)=(r,t) ->
exists u last gas,reached create_budget s deploy_site u /\gas_step s u ev /\gas_locals s u /\
has_word u(strlit "create_gas")gas /\spendable u ev+w2n gas=spendable s ev /\
evaluate(deploy_site,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Act F E.
unfold create_budget in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(gas_load(strlit "ev")64))as[v|]eqn:A in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
destruct(read_one_scalar _ _ _ A)as([gl] & ->).
pose proof(read_cell_word _ _ _ _ (gas_address_eval s _ ev 64 Act) A)as Reg.
set(x:=set_var(strlit "gl")(ValWord gl)s).
set(gas:=(gl-word_lsr gl 6)%w).
assert(G:has_word x(strlit "gl")gl)by(unfold x,has_word,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(B:eval x create_share=Some(ValWord gas)).
{ unfold create_share;cbn[eval extra.OPT_MMAP];rewrite !G;reflexivity. }
destruct(bool_decide _)in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
lazymatch type of E with context[evaluate(Dec _ _ _ _,?st)]=>change st with x in E end.
destruct(evaluate(Dec(strlit "create_gas") One create_share (Seq create_debit deploy_site),x))as[o z]eqn:D in E;injection E as -> <-.
rewrite evaluate_eqn in D;cbn[evaluate_body]in D;rewrite B in D.
set(y:=set_var(strlit "create_gas")(ValWord gas)x).
destruct(bool_decide _)in D;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate D].
lazymatch type of D with context[evaluate(Seq _ _,?st)]=>change st with y in D end.
destruct(evaluate(Seq create_debit deploy_site,y))as[o last]eqn:R in D;injection D as -> <-.
destruct(seq_split _ _ _ _ _ R)as[(u & Store & Run)|(Ne & Store)].
2:{
unfold create_debit in Store;rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store.
destruct(eval y _)as[[[ptr]| |]|]in Store;try(destruct F as[(v0 & ->)|(v0 & ->)];discriminate Store).
destruct(eval y _)in Store;try(destruct F as[(v0 & ->)|(v0 & ->)];discriminate Store).
destruct(mem_stores _ _ _ _)in Store;[injection Store as Eq _;congruence|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Store]. }
exists u,last,gas.
assert(Y:has_word y(strlit "create_gas")gas)by(unfold y,has_word,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(X:has_word y(strlit "gl")gl)by(unfold y,has_word,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact G]).
split.
- unfold create_budget;refine(reached_child _ _ _ _ _ _ _ (seq_right_run _ _ _ _ Store)).
eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact A|repeat constructor]]|eapply dec_run;[exact B|repeat constructor]].
- split;[exact(gas_store y u ev (gas_addr(strlit "ev")64) (Op asm.Sub [Var Local(strlit "gl");Var Local(strlit "create_gas")]) eq_refl Act Store)|].
split.
+ intros name I;rewrite(proj1(store_keeps_bindings _ _ _ _ Store)).
unfold y,x,set_var;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity.
+ split;[unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Store));exact Y|].
split;[|exact(conj Run eq_refl)].
assert(V:eval y(Op asm.Sub [Var Local(strlit "gl");Var Local(strlit "create_gas")])=Some(ValWord(gl-gas)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite X,Y;reflexivity. }
destruct(stored_word _ _ _ _ _ _ (gas_address_eval y _ ev 64 Act) V Store)as(_ & Balance & Keep).
unfold spendable,cell_nat,gas_cell;rewrite Balance,Reg,Keep by(intro Bad;apply offset_equal in Bad;change(dimword 64)with 18446744073709551616 in *;lia).
assert(L:w2n gas<=w2n gl).
{ unfold gas;rewrite word_sub_w2n;[lia|apply WORD_LS;rewrite w2n_lsr;change(w2n gl/64<=w2n gl);apply N.div_le_upper_bound;lia]. }
rewrite word_sub_w2n by(now apply WORD_LS);unfold y,x;cbn[set_var set_locals memory];lia.
Qed.
End QdpI.

Module QbSn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaNs QanG Q1W QT Qm6 QaI Qb5 QaK Qa1 QIN QTM QQ QbO Qab QJ Qac QN Qao.
Import Qasz QdpI Qbdj Qaq QhV.
Import QU Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Import ListNotations.


Definition creation_fee ev (p:prog 64):=forall (s t:S) r,mapped s ->frame_record ev ->active_child s ev ->
(r=None \/ (exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(p,s)=(r,t) ->spendable t ev<=spendable s ev.

Lemma creation_charge ev args:creation_fee ev(panLang.Call(Some(None,None))(strlit "charge_state_gas")args).
Proof.
intros s t r M Fr Act F E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
destruct(clock s=?0)eqn:Tick in E;[(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "charge_state_gas")args b ls rt).
{ exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
destruct(evaluate(b,set_locals ls(dec_clock s)))as[o z]eqn:Body in E.
pose proof(state_fee_meter s z ev _ args b ls rt o M Fr Act (or_intror eq_refl) Entry Body)as Bound.
destruct o as[[| | | |v|tag ex|evt]|];try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E).
- destruct(negb _)in E;[(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)|];injection E as _ <-;exact(Bound Logic.I).
- injection E as <- <-;apply Bound.
destruct F as[Bad|[(z0 & Bad)|(ex0 & Eq)]];[discriminate Bad|discriminate Bad|injection Eq as -> _;reflexivity].
Qed.

Lemma creation_assignment ev k e:creation_fee ev(Assign Local k e).
Proof.
intros s t r M Fr Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]in E;[|(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
repeat match type of E with context[if ?b then _ else _]=>destruct b eqn:? in E;try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E) end.
injection E as <- <-;reflexivity.
Qed.

Lemma creation_fee_pair ev c k e args:
creation_fee ev(If c (Seq (Assign Local k e)(panLang.Call(Some(None,None))(strlit "charge_state_gas")args)) panLang.Skip).
Proof.
intros s t r M Fr Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[[[w]| |]|]in E;try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E).
destruct(negb _)in E.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;reflexivity. }
destruct(seq_split _ _ _ _ _ E)as[(u & A & B)|(N & A)].
- assert(Au:active_child u ev).
{ rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(eval s e)in A;[|discriminate A].
repeat match type of A with context[if ?b then _ else _]=>destruct b eqn:? in A;try discriminate A end.
injection A as <-;exact Act. }
exact(N.le_trans _ _ _ (creation_charge ev args u t r(mapped_preserved _ _ _ _ A M)Fr Au F B)
(creation_assignment ev k e s u None M Fr Act(or_introl eq_refl) A)).
- exact(creation_assignment ev k e s t r M Fr Act F A).
Qed.

Definition creation_charge_site:=match after_alive with
| Dec _ _ _ (Seq q _) =>q | _=>panLang.Skip end.

Lemma creation_charge_checked ev:
gas_phrase ev creation_charge_site /\creation_fee ev creation_charge_site.
Proof.
split.
- apply gas_if,gas_seq;[apply gas_assign;unfold gas_name;intros [H|H];discriminate H|apply gas_charge].
- apply creation_fee_pair.
Qed.

Theorem creation_fee_split (s t:S) ev r:
mapped s ->frame_record ev ->active_child s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_alive,s)=(r,t) ->
(gas_step s t ev /\spendable t ev<=spendable s ev) \/
exists u last gas,reached after_alive s deploy_site u /\gas_step s u ev /\gas_locals s u /\
has_word u(strlit "create_gas")gas /\spendable u ev+w2n gas<=spendable s ev /\
evaluate(deploy_site,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Fr Act F E.
change(evaluate(Dec(strlit "new_account_charged") One (panLang.Const(n2w 0))
(Seq creation_charge_site create_budget),s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
set(x:=set_var(strlit "new_account_charged")(ValWord(n2w 0))s).
lazymatch type of E with context[evaluate(Seq _ _,?st)]=>change st with x in E end.
destruct(evaluate(Seq creation_charge_site create_budget,x))as[o z]eqn:R in E;injection E as -> <-.
destruct(creation_charge_checked ev)as[Steps Debit].
destruct(seq_split _ _ _ _ _ R)as[(y & A & B)|(N & A)].
- destruct(Steps x y None M Act (or_introl eq_refl) A)as(Move & Loc).
pose proof(Debit x y None M Fr Act (or_introl eq_refl) A)as Bound.
assert(Ay:active_child y ev)by(unfold active_child;rewrite(proj1 Move);exact Act).
destruct(create_budget_split y z ev r (mapped_preserved _ _ _ _ A M) Ay F B)
as(u & last & gas & Visit & Tail & Names & Arg & Credit & Run & End).
right;exists u,last,gas.
split.
+ refine(reached_trans _ _ _ _ _ _ _ Visit).
refine(reached_child _ _ _ _ _ _ _ (seq_right_run _ _ _ _ A)).
eapply reached_child;[apply reached_root|eapply dec_run;reflexivity].
+ split;[exact(gas_chain x y u ev Move Tail)|].
split.
* intros k H;rewrite (Names k H),(Loc eq_refl k H);destruct H as[->| ->];reflexivity.
* refine(conj Arg(conj _ (conj Run End)));rewrite Credit;exact Bound.
- left;exact(conj(proj1(Steps x z r M Act (or_intror F) A))(Debit x z r M Fr Act (or_intror F) A)).
Qed.
End QbSn.

Module QcBZ.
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
Import QbwF QanG Q98 Qasz QaRJ QQs QUC Qas QY QU QZ Qaq QRx QaE QQ Qab QJ Qac Qaa QaQ QN Qa8.
Import QbSn QhV QbD.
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




 
Definition creation_frame (post u:S) ev (rec:word 64):Prop:=
forall q,w2n rec<=w2n q ->(forall i,List.In i [64;72;192] ->q<>(ev+n2w i)%w) ->
memory u q=memory post q.

Theorem creation_budget_site post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(Live ev rec (ev+n2w 112)%w last /\creation_frame post last ev rec /\spendable last ev<=spendable post ev) \/
exists u stop gas,
reached after_sender post deploy_site u /\has_word u(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w u /\creation_frame post u ev rec /\
(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
has_word u(strlit "create_gas")gas /\spendable u ev+w2n gas<=spendable post ev /\
evaluate(deploy_site,u)=(o,stop) /\state_frame last=state_frame stop.
Proof.
intros M Fr Gap Before After F (v & final & At & Key & L & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Same:spendable v ev=spendable post ev).
{ destruct Fr as(_ & End & _);change(w2n ev+280<=2965299200)in End.
unfold spendable,cell_nat,gas_cell;rewrite !High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
destruct(creation_fee_split v final ev o(path_mapped _ _ _ _ M At) Fr (proj1(proj1 St)) F Run)
as[(Step & Bound)|(u & stop & gas & Site & Move & Loc & Arg & Bound & Tail & End)].
- left.
assert(StepLast:gas_step v last ev)by(change(gas_step v (state_frame last) ev);rewrite Exit;exact Step).
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v last Fr Gap Before After StepLast L)as(Next & Keep & _).
split;[exact Next|split].
+ intros q H Away;rewrite Keep by assumption;exact(High q H).
+ change(spendable(state_frame last)ev<=spendable post ev);rewrite Exit,<-Same;exact Bound.
- right;exists u,stop,gas.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & Keep & Hold).
rewrite Same in Bound.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj _ (conj Arg(conj Bound(conj Tail(eq_trans Exit End))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ intros q H Away;rewrite Keep by assumption;exact(High q H).
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End QcBZ.

Module QdpJ.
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
Import QKV Q98 QaP2 QcBZ QaUP QbRR QbRQ Qasz Q7v QQs Qak4 QbRS QrK Qa7a Qas QY QT QU Qm6 Qdm Qap QZ Qaq QaE QQ Qa6 QJI Qab Qai QJ Qac Qag Qaa QaQ QN QG QbD QhV Qa8.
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

Theorem creation_collision_budget input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
forall w fin gas,
reached after_sender post deploy_site w ->has_word w(strlit "contract_address")ca ->
Live ev rec (ev+n2w 112)%w w ->creation_frame post w ev rec ->
(exists owns,runtime_tables_owning w bs tx msg fence first owns /\owns ca 24) ->
has_word w(strlit "create_gas")gas ->spendable w ev+w2n gas<=spendable post ev ->
evaluate(deploy_site,w)=(o,fin) ->state_frame last=state_frame fin ->
exists v final,reached after_sender post gc_t2 v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\creation_frame post v ev rec /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
has_word v(strlit "create_gas")gas /\spendable v ev+w2n gas<=spendable post ev /\
evaluate(gc_t2,v)=(o,final) /\state_frame last=state_frame final.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
w fin gas At Key L Rec (owns & R & Own) ArgGas Budget Run Exit.
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa8.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(deploy_account input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & FirstKeep & Rest & Done).
destruct Held as(group & Group & Field).
assert(Path:reached after_sender post deploy_checks x)by
exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
set(C:=Live ev rec (ev+n2w 112)%w).
set(Hold:=fun u:S=>runtime_tables_owning u bs tx msg fence first group).
set(Ok:=fun u:S=>C u /\Hold u /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,state_frame b=state_frame a ->Ok a ->Ok b).
{ intros a b E (I & H & Keep).
refine(conj (paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal (@memory_globals HostMemory.HostMemory)E)(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)I)
(conj (owning_state_frame a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj Lx(conj Group(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
assert(Result:Ok exit).
{ destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Mx) KeyX Rest)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & RootRead & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries m bs tx msg fence first ca (ex_intro _ group(conj Rm Field)) Al (proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark) Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res group Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La & Ra & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path Root)) U P Time Floor Before After Fr Gap Cls Layout La RootRead)
as(Held & Hb & Lb).
exact(Move b exit Eb(conj Lb(conj(Held group Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit v Done Result)as(Lv & Rv & HighV).
assert(High:forall q,w2n rec<=w2n q ->memory v q=memory w q)by
exact(fun q Q=>eq_trans(HighV q Q)(FirstKeep q Q)).
exists v,final.
refine(conj (reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj Lv(conj _(conj (ex_intro _ group(conj Rv Field))(conj _(conj _(conj Eval(eq_trans Exit End))))))))).
- intros q Q Away;rewrite High by exact Q;exact(Rec q Q Away).
- unfold has_word,v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact ArgGas.
- destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
unfold spendable,cell_nat,gas_cell;rewrite !High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);exact Budget.
Qed.
End Loss.
End QdpJ.

Module QbSo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA Qa4o Qakd QaRJ Qadf QbMq Qcok QbAw QcBT QY Qrr Qdm Qaq QaC Qb5 Qaj Qaby QQ QeT QnI QN QbD QhV Qaci Qa8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example collision_shape:nonce_tail true=
Seq(refund_slot 184 "create_gas")(Seq refund_if_charged reject_push_tail).
Proof. reflexivity. Qed.

Local Example credit_safe:evm_free evm_quiet_fn refund_if_charged=true.
Proof. vm_compute;reflexivity. Qed.

Theorem collision_credit (s t:S) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_tail true,s)=(r,t) ->gas_cell t ev 32=gas_cell s ev 32 /\spendable t ev<=spendable s ev.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(refund_slot 184 "create_gas",s)=(None,u) /\
evaluate(refund_if_charged,u)=(None,v) /\evaluate(reject_push_tail,v)=(r,t)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(returning_sequence (refund_slot 184 "create_gas") _ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl Rest)as(w & B & C);exists u,w;auto.
- destruct(quiet_before_throw (refund_slot 184 "create_gas") _ s t ex(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw _ _ u t ex(proj1(mapped_preserved _ _ _ _ A M)) credit_safe Rest)as(w & B & C);exists u,w;auto. }
destruct Split as(u & v & A & B & C).
pose proof(mapped_preserved _ _ _ _ A M)as Mu.
pose proof(collision_store s u ev rec Fr Gap St A)as X.
pose proof(refund_optional_step ev rec Fr Gap u v Mu (proj1(proj1 X)) B)as Y.
pose proof(mapped_preserved _ _ _ _ B Mu)as Mv.
assert(Keep:forall i,i<>184 ->i<=192 ->gas_cell u ev i=gas_cell s ev i).
{ intros i Ne Small.
pose proof(proj1(proj1 St))as Ev.
pose proof A as E;unfold refund_slot in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:Addr;try discriminate E.
destruct(eval s (Op asm.Add[gas_load(strlit "ev")184;Var Local(strlit "create_gas")]))as[w|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:Write in E;try discriminate E.
destruct(checked_slot_word [184] (gas_addr(strlit "ev")184)
(Op asm.Add[gas_load(strlit "ev")184;Var Local(strlit "create_gas")]) s ev ptr w eq_refl Ev Addr V)
as(j & scalar & [<-|[]] & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ Addr V A))).
intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
split.
- refine(eq_trans (phrase_length reject_push_tail v t ev rec 2 r reject_push_effect Mv Fr Gap (proj1(proj1 Y)) C _) _).
+ destruct Flow as[(val & ->)|(ex & ->)];[exact Logic.I|reflexivity].
+ rewrite(optional_refund_length u v ev Mu Fr (proj1(proj1(proj1(proj1 X)))) B);apply Keep;lia.
- assert(Push:spendable t ev=spendable v ev).
{ destruct Flow as[(val & ->)|(ex & ->)].
- exact(reject_push_credit v t ev rec val Mv Fr (proj1(proj1(proj1 Y))) C).
- exact(reject_push_throw_credit v t ev rec ex Mv Fr (proj1(proj1(proj1 Y))) C). }
rewrite Push.
refine(N.le_trans _ _ _ (conditional_refund_meter u v ev Mu Fr (proj1(proj1(proj1(proj1 X)))) B) _).
unfold spendable,cell_nat;rewrite !Keep by lia;reflexivity.
Qed.
End QbSo.

Module QbSp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QanG Qasz Qadf QY Qm6 QaI QaC Qaj QaK QIN QQ QbO QJ Qac QN QbD QhV Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.
Lemma nonce_budget_route (s t:S) ev r:
mapped s ->active_child s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(gc_t2,s)=(r,t) ->
exists hit u last,reached gc_t2 s (nonce_arm hit)u /\gas_step s u ev /\gas_locals s u /\
FLOOKUP(locals u)(strlit "create_gas")=FLOOKUP(locals s)(strlit "create_gas") /\
spendable u ev=spendable s ev /\
evaluate(nonce_arm hit,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M A F E.
destruct(nonce_split _ _ _ F E)as[(Site & Done)|(Site & Run)].
{ exists true,s,t;refine(conj Site(conj _(conj _(conj eq_refl(conj eq_refl(conj Done eq_refl))))));repeat split;intros;reflexivity. }
set(slot:=match gc_rest2 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end).
set(store:=match gc_rest2 with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot (Seq store(nonce_arm false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(nonce_arm false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached gc_t2 s (Seq store(nonce_arm false))x).
{ eapply reached_child;[exact Site|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:gas_phrase ev store)by(apply gas_write;vm_compute;reflexivity).
assert(L:gas_locals s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u & Write & Tail)|(Bad & Write)].
- destruct(G x u None M A (or_introl eq_refl)Write)as(Step & Loc).
exists false,u,last;refine(conj (reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(conj _(conj _(conj Tail eq_refl)))))).
+ intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
+ change(evaluate(panLang.Store (gas_addr(strlit "ev")72)(panLang.Const(n2w 0)),x)=(None,u))in Write.
rewrite(proj1(store_keeps_bindings _ _ _ _ Write));unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(stored_word _ _ _ _ _ _ (gas_address_eval x _ ev 72 A)
(eq_refl:eval x (panLang.Const(n2w 0))=Some(ValWord(n2w 0))) Write)as(_ & _ & Keep).
unfold spendable,cell_nat,gas_cell;rewrite !Keep by(intro Bad;apply offset_equal in Bad;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity.
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try (destruct F as[(v0 & ->)|(v0 & ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0 & ->)|(v0 & ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.
End QbSp.

Module QbAy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFM QYQ Qbk5 QanG Q98 QcBZ QbSp Q2V Qadf QQs QbD5 QiY Qc1 QrK Qas QY QT QU Qm6 Qdm Qap QaT QZ Qaq QaE QQ Qa6 Qab Qai QJ Qac Qag Qaa QaQ QN QpO Qha QG QbD QhV.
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

Definition nonce_credit_entry (post last:S) ev rec ca o gas:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\
creation_frame post en ev rec /\
has_word after(strlit "create_gas")gas /\spendable en ev+w2n gas<=spendable post ev /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_nonce_credit (x z last:S) ls rt val addr ev rec ca o gas:
code x=guest_table ->
QJ.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists p final,reached after_sender post gc_t2 p /\has_word p(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w p /\creation_frame post p ev rec /\
(exists owns,runtime_tables_owning p bs tx msg fence first owns /\owns ca 24) /\
has_word p(strlit "create_gas")gas /\spendable p ev+w2n gas<=spendable post ev /\
evaluate(gc_t2,p)=(o,final) /\state_frame last=state_frame final) ->
nonce_credit_entry post last ev rec ca o gas.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & final & At & CA & L & Frame & (owns & R & Own) & Gas & Budget & Run & End).
pose proof(collision_sender x z p ls rt val addr C Ent A (proj1 M) At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_budget_route p final ev o Mp (proj1(proj1 St)) F Run)as(hit & u & stop & To & Step & Loc & GLoc & Paid & Arm & Exit).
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
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj _(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros q Q Away;exact(eq_trans(proj2(proj2(proj2 G))q Away)(Frame q Q Away)).
- unfold has_word;rewrite Names,GLoc;exact Gas.
- change(spendable(state_frame en)ev+w2n gas<=spendable post ev);rewrite Init;change(spendable u ev+w2n gas<=spendable post ev);now rewrite Paid.
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
Definition nonce_credit_exit (post last:S) ev rec ca o gas (hit:bool):Prop:=
exists u after stop addr,
Live ev rec (ev+n2w 112)%w u /\creation_frame post u ev rec /\
has_word after(strlit "create_gas")gas /\spendable after ev+w2n gas<=spendable post ev /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_nonce_credit_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
nonce_credit_entry post last ev rec ca o gas ->
exists hit,nonce_credit_exit post last ev rec ca o gas hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Frame & Gas & Budget & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(readable_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key L R Run)
as(u & t & v & At & A & KeyU & Lu & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After Layout
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros q Q Away;exact(eq_trans(Hi q Q)(Frame q Q Away)).
- split;[exact Gas|split].
+ assert(W:forall q,w2n rec<=w2n q ->memory after q=memory en q).
{ destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Q;rewrite(f_equal memory E:memory after=memory t).
exact(eq_trans(High q ltac:(lia))(Hi q Q)). }
destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
unfold spendable,cell_nat,gas_cell;rewrite !W by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);exact Budget.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(indexed_transfer_tables_same_data t after _ _ _ _ _ _ _ _ _ _ _ _ Data (f_equal memaddrs E)(f_equal be E) Tables)|].
split;[exact(executing_stack_data t after ev rec Data St)|].
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End QbAy.

Module Qbi7.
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
Import Qa4o QbwF Q98 QcBZ QdpJ QbSo QbAy QQs QiY QrK Qas QY QT QU Qfc QhB Qnw QiD Qdm Qap QaT QZ Qaq QaE QQ Qa6 Qab Qai QJ Qac Qaa QN QG QhV Qa8.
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

Definition creation_rejected (post last:S) ev rec:Prop:=
bank_words post last ev rec /\gas_cell last ev 32=gas_cell post ev 32 /\
spendable last ev<=spendable post ev.

Lemma creation_frame_view (post u:S) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->creation_frame post u ev rec ->
observed_equal post u ev rec /\gas_cell u ev 32=gas_cell post ev 32.
Proof.
intros (_ & Roof & _) Gap Keep.
assert(Top:w2n ev+280<=dimword 64)by(change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
split.
- intros q (Watch & _);apply Keep.
+ destruct Watch as[(i & I & ->)|Hi];[rewrite frame_slot_offset by lia|];lia.
+ intros i I;apply separated_live_slot;[exact(observation_outside ev rec q Gap Watch)|exact Top|cbn in I;lia].
- apply Keep;[rewrite frame_slot_offset by lia;lia|].
intros i I Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
Qed.

Theorem creation_collision_exit post last ev rec ca o gas:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas true ->
creation_rejected post last ev rec.
Proof.
intros M Fr Gap Flow (u & after & stop & addr & _ & Keep & _ & Bound & _ & _ & St & Hi & _ & _ & _ & _ & Next & Run & End).
pose proof(path_mapped _ _ _ _ M Next)as Ma.
destruct(collision_credit after stop ev rec o Ma Fr Gap St Flow Run)as(Len & Debit).
pose proof(proj1(collision_refund after stop ev rec o Ma Fr Gap St Flow Run))as Bank.
destruct(creation_frame_view post after ev rec Fr Gap (fun q Q Away=>eq_trans(Hi q Q)(Keep q Q Away)))as(Obs & Size).
change(creation_rejected post (state_frame last) ev rec);rewrite End.
split.
- split;[exact(proj1 Bank)|intros q W;exact(eq_trans(proj2 Bank q W)(Obs q W))].
- split;[exact(eq_trans Len Size)|change(spendable stop ev<=spendable post ev);lia].
Qed.

Theorem creation_after_alive input ctxt s0 k sys lower kb ev rec (x z last d:S) ca o ls rt val addr:
code x=guest_table ->
QJ.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
creation_rejected post last ev rec \/
exists gas,nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false.
Proof.
intros C Ent A Key post D start main Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow Alive.
destruct(creation_budget_site s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap Before After Flow Alive)as[(L & Keep & Bound)|(w & fin & gas & Site & CA & LiveW & Frame & Own & Arg & Bound & Run & End)].
- left;destruct(creation_frame_view post last ev rec Fr Gap Keep)as(Obs & Size).
exact(conj(conj(proj1(proj2(proj1(proj1 L)))) Obs)(conj Size Bound)).
- pose proof(creation_collision_budget s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb post last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Dispatch Body) U P Time Floor Order Before After Layout M Fr Gap St Al Flow
w fin gas Site CA LiveW Frame Own Arg Bound Run End)as Account.
pose proof(reach_nonce_credit s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls rt val addr ev rec ca o gas
C Ent A Key M Fr Gap Before After Flow Account)as Entry.
destruct(reach_nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec post last d ca o gas
D Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Entry)as[[] Case].
+ left;exact(creation_collision_exit post last ev rec ca o gas M Fr Gap Flow Case).
+ right;exists gas;exact Case.
Qed.
End Loss.
End Qbi7.

Module QdpK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjw Qa5O Qccy QUj Qayh Qa9R Q8M Qa4p Qa1T QaXQ Qc1 QaDa QrK QfE Qas QY QT QU Qap QaT QKU QSC QaE QQ Qa6 Qab Qai QJ QaY Qac Qaa QN Qam Qha QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

 
Theorem creation_guard_debit input ctxt s0 k d kb (entry result:S) m ca o lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (function_body guestFn_start_child)entry ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped entry ->Tables entry ->Key entry ca ->
has_word entry(strlit "cm")m ->has_word entry(strlit "kind")(n2w 2) ->
gas_cell entry m 32=panSem.Word ca ->FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->
create_flow o ->evaluate(function_body guestFn_start_child,entry)=(o,result) ->
exists z last,state_frame result=state_frame last /\creation_locals entry z /\creation_keys entry z /\
(forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q) /\
Tables z /\Key z ca /\preserves_reservations entry z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory entry a) /\
reached(function_body guestFn_start_child)entry create_guard z /\evaluate(create_guard,z)=(o,last).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M T K0 Cm Kind Cell Ptr Flow EntryRun.
destruct(creation_trace_run entry result m ca o (proj1 M) Cm Kind Cell Flow EntryRun)
as(z & last & Loc & (a & b & c & mid & e & f & A & (Del & _ & rv & Done) & B &
(MarkSite & AddrC & markval & Mark) & E & (VisitE & Arg & ret & Run) & F) & Guard & Tail & Exit).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first entry a ca A T K0)as(Ta & Ka).
destruct(creation_destroy input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca rv
D Site (reached_trans _ _ _ _ _ _ Route Del) Eq Layout (path_mapped _ _ _ _ M Del) Ta Ka SK Before After Done)
as(Tb & Kb & Step & HighB & MsgB).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kc0).
pose proof(path_mapped _ _ _ _ M MarkSite)as Mc.
destruct(resident_mark_created c mid bs pl rows n bo arr tx log builder msg fence first ca markval Mc Tc AddrC Kc0 Mark)
as(Tv & KeepV & HiV & WordsV).
pose proof(created_key_keep c mid bs tx msg fence first ca KeepV Kc0)as Kv.
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first mid e ca E Tv Kv)as(Te & Ke).
pose proof(reached_trans _ _ _ _ _ _ Route VisitE)as At.
pose proof(path_mapped _ _ _ _ M VisitE)as Me.
assert(Keys:creation_keys entry e).
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals mid),
(creation_writer_keys c mid guestFn_mark_account_created markval (proj1 Mc) (or_intror(or_introl eq_refl)) Mark k0 Mem),
(f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals entry).
exact(creation_writer_keys a b guestFn_destroy_storage rv (proj1(path_mapped _ _ _ _ M Del)) (or_introl eq_refl) Done k0 Mem). }
assert(Pass:preserves_reservations entry e bs tx msg fence first).
{ intros X H;exact(preserve_reservations_frame mid e _ _ _ _ _ E X(KeepV X
(preserve_reservations_frame b c _ _ _ _ _ B X (proj1(proj2 Step X (preserve_reservations_frame entry a _ _ _ _ _ A X H)))))). }
assert(High:forall q,scratchStart<=w2n q ->memory e q=memory entry q).
{ intros q H;rewrite(f_equal memory E:memory e=memory mid),HiV,(f_equal memory B:memory c=memory b),HighB,(f_equal memory A:memory a=memory entry);auto. }
assert(Msg:forall q,contained_word msg 176 q ->memory e q=memory entry q).
{ intros q H;rewrite(f_equal memory E:memory e=memory mid),WordsV,(f_equal memory B:memory c=memory b),MsgB,(f_equal memory A:memory a=memory entry);auto. }
pose proof(reached_return_time _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(creation_commit_entry input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D (reached_trans _ _ _ _ _ _ Site At) U P Me Te Arg Ke Floor Run (N.le_trans _ _ _ Time Bound))
as(en & fin & v & Visit & Addr & (R & Ix & Order & Links) & Kc & Own & Message & Scratch & Body & End).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(heap & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & BlockKey & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite BlockKey in BG;injection BG as <-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj1 journal_globals_fixed)) in J.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj2 journal_globals_fixed)) in Cap.
destruct(creation_commit en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit) R Ix Order Links SK K Before After J Cap Addr Kc Body)
as(New & Idx & Fields & All & Keep & Hi & Words).
pose proof(eq_trans F End)as Final.
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first fin z ca Final
(conj New(conj Idx(conj Fields All))) (created_key_keep en fin _ _ _ _ _ _ Keep Kc))as(Tz & Kz).
exists z,last;split;[exact Exit|split;[exact Loc|]].
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Keys;[exact Ptr|cbn[frame_keys List.map List.In];auto 8]).
split.
{ intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(creation_writer_keys en fin guestFn_modify_state_commit v (proj1(path_mapped _ _ _ _ Me Visit))
(or_intror(or_intror eq_refl)) Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
{ intros q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch m Gm)q Low Above);exact(High q Low). }
refine(conj Tz(conj Kz(conj _(conj _(conj Guard Tail))))).
- intros X H;exact(preserve_reservations_frame fin z _ _ _ _ _ Final X(Keep X(Own X(Pass X H)))).
- intros q In;rewrite(f_equal memory Final:memory z=memory fin),Words,Message,Msg;assumption || reflexivity.
Qed.
End Entry.
End QdpK.

Module QbNb.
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
Import Qa0w QbAx Q8M QaCv Qadf Qu5 QlS Qti QY QT QU QQ Qat QbO Qab QJ Qac Qaa QN Qqg.
Open Scope N_scope.

Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Theorem creation_gas_marks (s t:S) sp fp ca sender r gas:
mapped s ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
has_word s(strlit "contract_address")ca ->has_word s(strlit "sender_address")sender ->
has_word s(strlit "create_gas")gas ->create_flow r ->evaluate(nonce_tail false,s)=(r,t) ->
exists x z,reached(nonce_tail false)s creation_message x /\state_frame x=state_frame s /\
has_word x(strlit "contract_address")ca /\has_word x(strlit "sender_address")sender /\
has_word x(strlit "child_mark")sp /\has_word x(strlit "child_mem_mark")fp /\
has_word x(strlit "create_gas")gas /\evaluate(creation_message,x)=(r,z) /\state_frame t=state_frame z.
Proof.
intros M Sp Fp Ca Sender Gas Flow Run.
rewrite creation_tail_shape in Run|-*.
destruct(marker_binding s t (strlit "child_mark") (strlit "scratch_mark") (strlit "scratch_ptr") _ _ (proj1 M)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Flow Run)
as(a & u & last & At & Read & -> & Body & End).
rewrite Sp in Read;injection Read as <-.
destruct(marker_binding _ last (strlit "child_mem_mark") (strlit "frame_mem_mark") (strlit "frame_mem_ptr") _ _ (proj1(path_mapped _ _ _ _ M At))
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Flow Body)
as(b & x & z & Next & Get & -> & Tail & Exit).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some b)in Get;rewrite Fp in Get;injection Get as <-.
eexists;exists z;split;[exact(reached_trans _ _ _ _ _ _ At Next)|].
split;[reflexivity|];split;[|split;[|split;[|split;[|split;[|exact(conj Tail(eq_trans End Exit))]]]]].
all:unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Lemma creation_argument_gas {F}(s:state 64 F) vs ls rt gas:
has_word s(strlit "create_gas")gas ->
extra.OPT_MMAP(eval s)creation_actuals=Some vs ->
lookup_code guest_table(strlit "child_message")vs=Some(function_body guestFn_child_message,(ls,rt)) ->
has_word(set_locals ls(dec_clock s))(strlit "gas")gas.
Proof.
intros Arg Args Look.
cbn [creation_actuals extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.

Theorem creation_message_gas (x z:S) ev sp fp ca sender r forwarded:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->
has_word x(strlit "contract_address")ca ->has_word x(strlit "sender_address")sender ->
has_word x(strlit "child_mark")sp ->has_word x(strlit "child_mem_mark")fp ->
has_word x(strlit "create_gas")forwarded ->create_flow r ->evaluate(creation_message,x)=(r,z) ->
exists m site last bank,reached creation_message x creation_begin site /\
has_word site(strlit "cm")m /\has_word site(strlit "contract_address")ca /\
has_word site(strlit "child_mark")sp /\has_word site(strlit "child_mem_mark")fp /\
memaddrs x m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals site=globals x |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 16=panSem.Word sender /\gas_cell site m 32=panSem.Word ca /\
gas_cell site m 152=gas_cell x ev 168 /\gas_cell site m 160=gas_cell x ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory x a) /\
gas_cell site m 40=panSem.Word forwarded /\gas_cell site m 48=panSem.Word bank /\
evaluate(creation_begin,site)=(r,last) /\state_frame z=state_frame last.
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark Arg Flow Run.
destruct(quiet_binding_run x z _ _ (strlit "child_message") creation_actuals creation_begin r (proj1 M)
ltac:(vm_compute;reflexivity) Flow Run)as(b & ls & rt & t & val & last & Entry & Body & Shape & Ty & Tail & End).
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(child_entry_arguments(dec_clock x) vs b ls rt Fn)as(-> & gas & bank & Typed).
destruct(creation_formals x vs ls rt sender ca Args Fn Sender Ca)as(Caller & To).
set(en:=set_locals ls(dec_clock x))in *.
destruct(child_message_inherits_access en t ev fp sp gas bank val (proj1 M) E Sp Fp Ord Parent Roof Typed Body)
as(m & -> & Valid & Low & High & A & B).
pose proof(creation_argument_gas x vs ls rt forwarded Arg Args Fn)as Input.
pose proof(proj1(proj2 Typed))as Value.
fold en in Input;unfold has_word in Input,Value;rewrite Input in Value;injection Value as <-.
destruct(constructed_child_endowment en t fp sp forwarded bank (ValWord m)
(proj1 M) Sp Fp Ord Typed Body)as(m' & [= <-] & Debit & Bank).
destruct(constructed_child_addresses en t fp sp forwarded bank sender ca (ValWord m)
(proj1 M) Sp Fp Ord Typed Caller To Body)as(m' & [= <-] & From & Dest).
destruct(child_message_globals en t fp sp (ValWord m) (proj1 M) Sp Fp Ord Body)as(m' & [= <-] & _ & _ & Globals).
destruct(constructed_child_message_footprint en t fp sp forwarded bank (ValWord m)
(proj1 M) Sp Fp Ord Typed Body)as(region & Above & Limit & Outside).
exists m,(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)),last,bank.
split;[exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Body Shape Ty))|].
split;[|split;[|split;[|split]]].
1-4:unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B(conj _(conj Debit(conj Bank(conj Tail End)))))))))))).
intros a H;apply Outside;unfold outside_allocation;lia.
Qed.
End QbNb.

Module QdpL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q98 Qbi7 Q8M QbNb QbAy Qadf QQs QiY Qas QY QU QhB Qdm QZ Qaq QQ Qab QJ Qac Qaa QaQ QN QpO Qha QbD QhV.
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

Theorem creation_launch_site post last ev rec ca o gas:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->create_flow o ->
nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->
exists a site final m sp fp sender bank,
reached after_sender post (nonce_tail false) a /\
reached (nonce_tail false) a creation_begin site /\evaluate(creation_begin,site)=(o,final) /\
state_frame last=state_frame final /\executing_stack_state a ev rec /\
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first /\
readable_key bs tx msg fence first a sender /\
(exists owns,runtime_tables_owning a bs tx msg fence first owns /\owns ca 24) /\
has_word site(strlit "cm")m /\has_word site(strlit "contract_address")ca /\
has_word site(strlit "child_mark")sp /\has_word site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
globals site=globals a |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 16=panSem.Word sender /\gas_cell site m 32=panSem.Word ca /\
gas_cell site m 152=gas_cell a ev 168 /\gas_cell site m 160=gas_cell a ev 176 /\
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) /\
gas_cell site m 40=panSem.Word gas /\gas_cell site m 48=panSem.Word bank /\
observed_equal post site ev rec /\gas_cell site ev 32=gas_cell post ev 32 /\
spendable site ev+w2n gas<=spendable post ev.
Proof.
intros M Fr Gap Flow (u & a & stop & sender & _ & Keep & Arg & Bound & Held & Tables & Stack & Hi & _ & Ca & Sender & Key & Path & Run & Result).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Cap).
rewrite Sp in Ptr;injection Ptr as <-.
destruct(creation_gas_marks a stop sp fp ca sender o gas Ma Sp Fp Ca Sender Arg Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Gx & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(creation_message_gas x z ev sp fp ca sender o gas Mx ltac:(rewrite G;exact Ev)
ltac:(rewrite G;exact Sp) ltac:(rewrite G;exact Fp) Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Gx Flow Body)as(m & site & final & bank & Visit & Cm & Cs & Ms & Fs & _ & Fits & Room & Gl & From & To & A & B & Outside & Gas & Bank & Tail & Exit).
rewrite G in Gl;unfold gas_cell in A,B;rewrite W in A,B,Outside.
exists a,site,final,m,sp,fp,sender,bank.
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ At Visit)|split;[exact Tail|]]].
split;[exact(eq_trans Result(eq_trans End Exit))|].
refine(conj Stack(conj Tables(conj Key(conj Held(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Fits(conj Room(conj Cap(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Gas(conj Bank _))).
destruct(creation_frame_view post site ev rec Fr Gap
(fun q Q Away=>eq_trans(Outside q(or_intror (N.le_trans _ _ _ Cap Q)))(eq_trans(Hi q Q)(Keep q Q Away))))as(Obs & Size).
split;[exact Obs|split;[exact Size|]].
unfold spendable,cell_nat,gas_cell;rewrite !Outside by(right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);exact Bound.
Qed.
End Loss.
End QdpL.

Module QdpM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q98 Qbi7 Q8M QbNb QbAy Qadf QQs QiY Qas QY QU QhB Qdm QZ Qaq QQ Qab QJ Qac Qaa QaQ QN QpO Qha QbD QhV.
Import QdpL QaKI QT QDW Qhb.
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

Theorem creation_start_gas post last ev rec ca o gas:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->create_flow o ->
nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->
exists a site final m sp fp sender bank r,
reached after_sender post (nonce_tail false) a /\
reached (nonce_tail false) a (function_body guestFn_start_child) site /\
evaluate(function_body guestFn_start_child,site)=(r,final) /\
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
has_word site(strlit "kind")(n2w 2) /\scalar_locals site resume_args /\
has_word site(strlit "out_start")(n2w 0) /\has_word site(strlit "out_size")(n2w 0) /\
state_frame last=state_frame final /\executing_stack_state a ev rec /\
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first /\
readable_key bs tx msg fence first a sender /\
(exists owns,runtime_tables_owning a bs tx msg fence first owns /\owns ca 24) /\
has_word site(strlit "cm")m /\has_word site(strlit "contract_address")ca /\
has_word site(strlit "child_mark")sp /\has_word site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
globals site=globals a |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 16=panSem.Word sender /\gas_cell site m 32=panSem.Word ca /\
gas_cell site m 152=gas_cell a ev 168 /\gas_cell site m 160=gas_cell a ev 176 /\
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) /\
gas_cell site m 40=panSem.Word gas /\gas_cell site m 48=panSem.Word bank /\
observed_equal post site ev rec /\gas_cell site ev 32=gas_cell post ev 32 /\
spendable site ev+w2n gas<=spendable post ev.
Proof.
intros M Fr Gap Flow Nonce.
destruct(creation_launch_site s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas M Fr Gap Flow Nonce)
as(a & caller & stop & m & sp & fp & sender & bank & Path & Next & Run & Exit & St & Tables & Key & Held &
Cm & Ca & Ms & Fs & Low & Fits & Room & Cap & G & From & To & A & B & Outside & Gas & Bank & Obs & Len & Budget).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Path) Next)as Mc.
destruct(creation_kind caller stop m sp fp ca o (proj1 Mc) Cm Ms Fs Ca Flow Run)
as(site & final & r & At & Eq & Msg & Kind & Mark & Mem & Start & Size & Contract & Scalar & Body & End & Result).
exists a,site,final,m,sp,fp,sender,bank,r.
refine(conj Path(conj(reached_trans _ _ _ _ _ _ Next At)(conj Body(conj Result(conj Kind(conj Scalar(conj Start(conj Size _)))))))).
refine(conj(eq_trans Exit End)(conj St(conj Tables(conj Key(conj Held _))))).
refine(conj Msg(conj Contract(conj Mark(conj Mem(conj Low(conj Fits(conj Room(conj Cap _)))))))).
rewrite (f_equal globals Eq:globals site=globals caller).
unfold observed_equal,spendable,cell_nat,gas_cell;rewrite (f_equal memory Eq:memory site=memory caller).
exact(conj G(conj From(conj To(conj A(conj B(conj Outside(conj Gas(conj Bank(conj Obs(conj Len Budget)))))))))).
Qed.
End Loss.
End QdpM.

Module QbSq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q98 Qjw Qa5N QdpK Q8M QbAy QdpM QawE Q2V Qaut QiY QrK Qas QY Qhb QU QhB Qap Qkp QaT QZ QbM Qaq Qbg QKU QaK QaE QQ Qa6 Qab Qai QNC QJ Qac Qaa Qqy QN Qha QG QbD QhV Qbs.
Import Qc1.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Theorem creation_depth_gas input ctxt s0 k d kb post last ev rec ca o gas lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d after_sender post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->len_aligned post ev ->
aligned 3 ca ->w2n msg+176<=w2n ca ->create_flow o ->
nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault post last ev rec) \/
exists z final m bank rv sender sp,
o=Some(panSem.Return(ValWord(n2w 1))) /\
reached frame_dispatch_call d open_target z /\evaluate(open_target,z)=(Some(panSem.Return rv),final) /\
state_frame last=state_frame final /\Tables z /\Key z ca /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\
has_word z(strlit "child_mark")sp /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\gas_cell z m 32=panSem.Word ca /\
gas_cell z m 16=panSem.Word sender /\readable_key bs tx msg fence first z sender /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=w2n rec /\
gas_cell z m 40=panSem.Word gas /\gas_cell z m 48=panSem.Word bank /\
active_child z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
empty_word z /\observed_equal post z ev rec /\len_aligned z ev /\
spendable z ev+w2n gas<=spendable post ev.
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce.
destruct(creation_start_gas s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas M Fr Gap Flow Nonce)
as(a & entry & result & m & sp & fp & sender & bank & r & Path & Next & Run & Outcome & Kind & Scalars & Start & Size & Back &
St & T & KeyA & Held & Cm & Ca & Ms & Fs & Low & Fits & Room & Cap & Gl & From & To & A & B & Outside & Gas & Bank & Obs & Length & Budget).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as At.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(creation_tables a entry _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
assert(Pass:preserves_reservations a entry bs tx msg fence first).
{ intros owns R.
refine(runtime_tables_heap_frame a entry bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
pose proof(created_key_keep a entry bs tx msg fence first ca Pass (conj Al(conj CaLow Held)))as K.
assert(Ptr:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Rflow:create_flow r)by(destruct Outcome as[(_ & Ret)|(ex & -> & ->)];[now left|right;exists ex;reflexivity]).
pose proof(reached_trans _ _ _ _ _ _ Route At)as Dispatch.
destruct(creation_guard_debit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb entry result m ca r lower
D Site Dispatch U P Time Floor Eq Layout SK Before After Me Te K Cm Kind To Ptr Rflow Run)
as(z & final & Exit & Loc & Keys & Hi & Tz & Kz & Hold & Words & Guard & Tail).
assert(High:forall q,w2n m<=w2n q ->memory z q=memory entry q)by(intros;apply Hi;lia).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Fields:forall i,i<280 ->gas_cell z ev i=gas_cell entry ev i)by(intros;apply High;rewrite frame_slot_offset by lia;lia).
pose proof(proj1 St)as(Ev & Cur & (w & Empty) & _).
assert(Active:active_child z ev)by(unfold active_child;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Ev|cbn[frame_keys List.map List.In];auto 8]).
assert(Current:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Cur|cbn[frame_keys List.map List.In];auto 8]).
assert(Em:empty_word z)by(exists w;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Empty|cbn[frame_keys List.map List.In];auto 8]).
assert(Seen:observed_equal post z ev rec).
{ intros q I;rewrite High;[exact(Obs q I)|].
destruct I as([(i & Small & ->)|Big] & _);[rewrite frame_slot_offset by lia|];lia. }
assert(Le:len_aligned z ev)by(exact(len_aligned_keep post z ev Len(eq_trans(Fields 32 ltac:(lia))Length))).
assert(Paid:spendable z ev+w2n gas<=spendable post ev)by(unfold spendable,cell_nat;rewrite !Fields by lia;exact Budget).
destruct(creation_depth entry z final m r (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm Rflow Tail)
as[(ex & Err & Same)|(rv & dep & Ret & Cell & Depth & Open & Body)].
- left;exists ex.
destruct Outcome as[(_ & val & V)|(_ & _ & V)];[rewrite Err in V;discriminate V|].
split;[now rewrite <-V|].
change(launch_fault post (state_frame last) ev rec);rewrite Back,Exit,Same.
exact(conj Active(conj Current(conj Em(conj Seen(conj Le (N.le_trans _ _ _ (N.le_add_r _ _) Paid)))))).
- right;exists z,final,m,bank,rv,sender,sp.
destruct Outcome as[(One & _)|(ex & Err & V)];[|rewrite V,Err in Ret;discriminate Ret].
rewrite Ret in Body.
refine(conj One(conj(reached_trans _ _ _ _ _ _ Dispatch(reached_trans _ _ _ _ _ _ Guard Open))(conj Body(conj(eq_trans Back Exit)(conj Tz(conj Kz _)))))).
destruct Loc as(Snap & Names).
split;[unfold has_word;rewrite Names by auto;exact Cm|].
split;[unfold has_word;rewrite Names by auto;exact Kind|].
split.
{ intros key [<-|In];[exact Snap|].
destruct(Scalars key In)as(w0 & H);exists w0;unfold has_word;rewrite Names by auto;exact H. }
split;[unfold has_word;rewrite Names by(right;right;left;reflexivity);exact Ms|].
split;[exact Room|split;[exact Cap|]].
split;[unfold has_word;rewrite Names by(right;right;cbn[resume_args List.map List.In];auto 8);exact Start|].
split;[unfold has_word;rewrite Names by(right;right;cbn[resume_args List.map List.In];auto 8);exact Size|].
split;[unfold has_word;rewrite Names by(right;right;cbn[resume_args List.map List.In];auto 8);exact Ca|].
split;[unfold gas_cell;rewrite High;[exact To|rewrite frame_slot_offset by lia;lia]|].
split;[unfold gas_cell;rewrite High;[exact From|rewrite frame_slot_offset by lia;lia]|].
split.
{ refine(readable_key_keep entry z bs tx msg fence first sender Hold _).
exact(readable_key_keep a entry bs tx msg fence first sender Pass KeyA). }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
split;[lia|split;[lia|]].
pose proof(w2n_lt ev).
split;[unfold gas_cell;rewrite High;[exact Gas|rewrite frame_slot_offset by lia;lia]|].
split;[unfold gas_cell;rewrite High;[exact Bank|rewrite frame_slot_offset by lia;lia]|].
exact(conj Active(conj Current(conj Em(conj Seen(conj Le Paid))))).
Qed.
End Entry.
End QbSq.

Module QbSr.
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
Import QY QT QU QdR Qc6 QZ Q8G QbM Qaq QQ QSN Qhe Qqu QnD Qjl Qkl QN QbD QhV Qay.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_open_gas (s opened entry:S) m ca ev rec child cr gas bank:
mapped s ->guest_arenas s ->empty_word s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->w2n m<=w2n ev ->gas_cell s m 32=panSem.Word ca ->
has_word s(strlit "msg")m ->has_word s(strlit "kind")(n2w 2) ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) ->
gas_cell s m 40=panSem.Word gas ->gas_cell s m 48=panSem.Word bank ->
gas_cell entry child 32=panSem.Word(n2w 0) /\spendable entry child=w2n gas.
Proof.
intros M A Em Fr Ev Prev Ptr Room Before Target Msg Kind Open G C Keep Gas Bank.
pose proof A as(hp & fp & sp & (Hp & Fp & Sp) & Ord).
rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & Floor & Low & _).
assert(P:arena_pointers s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:continuation_word s)by(exists rec;exact Prev).
pose proof(returned_frame_open_length s opened ev m fp m _ _ M Ev Msg Fp Ptr Low (or_intror(N.le_refl _)) Room (load_cell_word s m 120) Open)as CodeRoom.
destruct(frame_open_empty_buffer s opened ev(n2w 2)m _ M A Ev Cont Kind Msg Open)
as(ch & [= <-] & _ & Fc & Zero & _).
destruct(frame_open_message_memory s opened ev(n2w 2)m fp m _ gas bank _ M Ev Cont Kind Msg Fp Ptr Low(N.le_refl _)Room
(load_cell_word s m 120)CodeRoom Gas Bank Open)as(ch & _ & [= <-] & _ & Cut & _ & Charge & _).
destruct(frame_open_marks_and_spill s opened ev(n2w 2)m fp m _ gas bank _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room
(load_cell_word s m 120)CodeRoom Gas Bank Open)as(ch & [= <-] & _ & _ & _ & Spill).
pose proof(open_preserves_arenas s opened _ M A Open Logic.I)as Post.
destruct(opened_placed_stack s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(load_cell_word s m 120)CodeRoom Open Post)
as(cc & rc & [= <-] & _ & Cur & Bottom & Gap & _).
rewrite G,Cur in C;injection C as <-.
assert(Fields:forall i,i<280 ->gas_cell entry child i=gas_cell opened child i).
{ intros i I;apply Keep;intros(j & Small & Eq);apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
split;[rewrite Fields by lia;exact Zero|].
unfold spendable,cell_nat;rewrite !Fields by lia;rewrite Charge,Spill;change(w2n gas+0=w2n gas);lia.
Qed.
End QbSr.

Module QbSs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QauX QY QfD QhB Qkp Qc6 QZ Qaq QaK QFJ Qag QN QbD QhV.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma opened_launch_result (s en head last fin:S) ev rec m c r kind:
frame_record ev ->w2n rec+104<=w2n ev ->w2n m+176<=w2n rec ->
frame_record c ->w2n r+104<=w2n c ->w2n c+280<=w2n m ->
kind<>n2w 0 ->frame_link head r ev rec kind m ->
gas_cell head c 32=panSem.Word(n2w 0) ->
(forall a,w2n m<=w2n a ->memory head a=memory en a) ->
memory_globals fin=memory_globals last ->
observed_equal s en ev rec ->len_aligned en ev ->
spendable en ev+spendable head c+2<=spendable s ev ->
(active_child last c /\FLOOKUP(globals last)(strlit "cur_cont")=Some(ValWord r) /\
spendable last c<=spendable head c /\
(forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c<=w2n a) ->precompile_observed_cell_bf c a ->handler_outside c r a ->memory last a=memory head a)) ->
launch_result s fin ev rec.
Proof.
intros Fr Gap Below Fc Sep EndC Kind Link Zero High End Obs Len Credit (Al & Cl & Paid & Protect).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
assert(Ext:forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c+280<=w2n a \/a=(c+n2w 32)%w) ->
a<>(r+n2w 32)%w ->memory fin a=memory head a).
{ intros a A Place Apart;rewrite(f_equal fst End:memory fin=memory last).
apply Protect;[exact A| | |].
- destruct Place as[L|[H| ->]];[auto|right;lia|right;rewrite frame_slot_offset by lia;lia].
- destruct Place as[L|[H|Eq]];[left;left;left;lia|left;left;auto|right;exists 32;auto].
- split;[|exact Apart].
intros i I Eq;assert(B:i<280 /\i<>32)by(cbn in I;intuition lia).
destruct Place as[L|[H| ->]].
+ rewrite Eq,frame_slot_offset in L by lia;lia.
+ rewrite Eq,frame_slot_offset in H by lia;lia.
+ apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Above:forall a,w2n m<=w2n a ->memory fin a=memory en a).
{ intros a B;rewrite Ext;[apply High;exact B|lia|right;left;lia|intros ->;rewrite frame_slot_offset in B by lia;lia]. }
assert(Fields:forall i,i<280 ->gas_cell fin ev i=gas_cell en ev i).
{ intros i I;apply Above;rewrite frame_slot_offset by lia;lia. }
split.
- intros a H;rewrite Above;[exact(Obs a H)|].
destruct H as([(i & Small & ->)|Hi] & _);[rewrite frame_slot_offset by lia;lia|lia].
- split;[apply(len_aligned_keep en fin ev Len);exact(Fields 32 ltac:(lia))|].
right;exists c,r,kind,m.
unfold active_child;rewrite(f_equal snd End:globals fin=globals last).
split;[exact Al|split;[exact Cl|split;[exact Fc|split;[exact Sep|split;[lia|split;[exact Kind|]]]]]].
split.
+ assert(K:forall i,i<104 ->i<>32 ->gas_cell fin r i=gas_cell head r i).
{ intros i I Ne;apply Ext;[rewrite frame_slot_offset by lia;lia|left;rewrite frame_slot_offset by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
unfold frame_link;rewrite !K by lia;rewrite Ext;[exact Link|lia|left;lia|intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia].
+ split.
* apply fresh_len_aligned;unfold gas_cell;rewrite Ext;[exact Zero|rewrite frame_slot_offset by lia;lia|auto|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
* assert(Parent:spendable fin ev=spendable en ev)by(unfold spendable,cell_nat;rewrite !Fields by lia;reflexivity).
assert(Same:spendable fin c=spendable last c)by(unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst End:memory fin=memory last);reflexivity).
lia.
Qed.
End QbSs.

Module QdpN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q98 Qjw QbSq QUj Qave Q8M QbAy QaDb QbSr Qavf Qbe0 Q2V Qaut QauX QbSs QbbJ QaXQ Qaq0 QiY Qc1 QrK QfE Qas QY QhB Qap Qkp QaT QZ QbM Qaq Qbg Qak QaE QbS QQ Qa6 Qab Qai QJ QaY Qac Qag Qaa QN Qha QG QhV Qbs Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Theorem creation_start_result input ctxt s0 k d kb post last ev rec ca o gas lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d after_sender post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->len_aligned post ev ->
aligned 3 ca ->w2n msg+176<=w2n ca ->create_flow o ->
nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->
observed_equal s post ev rec ->spendable post ev+2<=spendable s ev ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault s last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result s last ev rec).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce Prior Credit.
destruct(creation_depth_gas s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb post last ev rec ca o gas lower
D Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce)
as[(ex & Err & Ev & Cur & Em & Obs & Length & Debit)|
(z & done & m & bank & rv & sender & sp & Ret & Reach & Eval & Back & Tbl & K & Cm & Kind & Sc & Sp & Room & Cap &
Off & Size & Ca & Target & From & Sender & Ptr & Low & Below & Gas & Bank & Ez & Cz & Empty & Obs & Length & Budget)].
{ left;exists ex;refine(conj Err(conj Ev(conj Cur(conj Em(conj _(conj Length _)))))).
- intros q Q;exact(eq_trans(Obs q Q)(Prior q Q)).
- lia. }
right;split;[exact Ret|].
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Top Site) Reach)as Mz.
destruct(creation_start_site frame_dispatch_call d z done m ca ev rec sp rv Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ & Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt ev);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact Target) Msg Tag Open G C Other)
as(Fc & Bottom & Sep & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower.
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.

destruct(creation_open_gas op opened entry m ca ev rec child cr gas bank Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact Target) Msg Tag Open G C Other
ltac:(unfold gas_cell;rewrite Me;exact Gas) ltac:(unfold gas_cell;rewrite Me;exact Bank))as(Zero & Total).
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach (proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ refine(readable_key_keep z entry bs tx msg fence first sender _ Sender).
intros owns Rt;exact(proj1 Switch owns(preserve_reservations_frame z op bs tx msg fence first E owns Rt)). }
assert(Start:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Visit ltac:(cbn;auto))as Em.
pose proof(paid_start_debit input ctxt s0 k lower entry final child cr out m D Top Visit Em Act C Fc Sep Bottom Link Start U P TimeE Call)as Paid.
refine(opened_launch_result s z entry final last ev rec m child cr (n2w 2) Fr Gap Below Fc Sep Cut ltac:(discriminate)
Record Zero Upper (eq_trans(f_equal (@memory_globals _) Back)End) _ Length _ Paid).
- intros q Q;exact(eq_trans(Obs q Q)(Prior q Q)).
- rewrite Total;lia.
Qed.
End Entry.
End QdpN.

Module QbSt.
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
Import QbwF Qa5L Q98 Q1W Qbi7 QdpN Qaut QauX QaRJ QQs QbMq QiY Qcok QrK QcBT Qas QY QT QU QhB Qdm Qap Qkp QaT Qaq Qaby QaE QbC QQ Qa6 Qai QJ QaY Qac QbE Q2b Qaa QaQ QN QG QhV.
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

Lemma insufficient_credit (initial t:S) ev rec r:
mapped initial ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state initial ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,initial)=(r,t) -> creation_rejected initial t ev rec \/creation_warming initial t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(split_comparison _ _ _ M Flow Run)as[(u & last & Eq & Rej & Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code initial),
(f_equal (@memaddrs 64 _) Eq:memaddrs u=memaddrs initial);exact M).
pose proof(refund_equal ev rec initial u Eq St)as A.
change(evaluate(reject_push_tail,u)=(r,last))in Rej.
assert(Fl:launch_flow r)by(destruct Flow as[(v & ->)|(v & ->)];[exact Logic.I|reflexivity]).
pose proof(refund_phrase_step ev rec Fr Gap _ u last 2 _ reject_push_effect Mu(proj1(proj1 A)) Rej Fl)as B.
pose proof(phrase_length _ u last ev rec 2 r reject_push_effect Mu Fr Gap (proj1(proj1 A)) Rej Fl)as Len.
split;[exact(proj1(refund_join ev rec initial u t A(refund_join ev rec u last t B
(refund_equal ev rec last t Exit(proj1(proj1 B))))))|].
change(gas_cell(state_frame t)ev 32=gas_cell(state_frame initial)ev 32 /\spendable(state_frame t)ev<=spendable(state_frame initial)ev).
rewrite Exit,<-Eq;split;[exact Len|].
change(spendable last ev<=spendable u ev).
destruct Flow as[(v & ->)|(ex & ->)].
- rewrite(reject_push_credit u last ev rec v Mu Fr (proj1(proj1(proj1 A))) Rej);reflexivity.
- rewrite(reject_push_throw_credit u last ev rec ex Mu Fr (proj1(proj1(proj1 A))) Rej);reflexivity.
Qed.

Theorem creation_sender_result input ctxt s0 k sys lower kb ev rec (x z last d:S) ca o ls rt val addr:
code x=guest_table ->
QJ.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
state_frame d=state_frame s ->w2n msg+176<=w2n ca ->
has_word post(strlit "contract_address")ca ->warm_relative_key post(load_table(memory post)ev 168)ca ->
Live ev rec (ev+n2w 112)%w post ->
(exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24) ->
len_aligned post ev ->observed_equal s post ev rec ->spendable post ev+2<=spendable s ev ->
evaluate(after_sender,post)=(o,last) ->
creation_rejected post last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault s last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result s last ev rec).
Proof.
intros C Ent A Key post D start main Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow
Eq CaLow LocalKey Safe L Held Len Prior Credit Run.
destruct(insufficient_credit post last ev rec o M Fr Gap (proj1(proj2(proj1(proj1 L)))) Flow Run)as[Bad|Warm];[now left|].
pose proof(reach_alive s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb post last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Dispatch Body) U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o M Fr Gap St
Before After LocalKey Safe L Flow Held Warm))as Alive.
destruct(creation_after_alive s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x z last d ca o ls rt val addr
C Ent A Key D Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow Alive)as[Bad|(gas & Nonce)];[now left|].
right;exact(creation_start_result s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb post last ev rec ca o gas lower
D (reached_trans _ _ _ _ _ _ Sys Dispatch) Body U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Dispatch))
Floor Eq Layout Order Before After M Fr Gap Len Al CaLow Flow Nonce Prior Credit).
Qed.
End Loss.
End QbSt.

Module QbSu.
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
Import Qbi7 QbeZ Q8M Qaut QauX QbMq QbAw QaQV Qel QU QhB Qkp Qaq QFt QbC QQ QPs Qea Qac QN QhV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_stopped (s post last:S) ev rec r:
create_flow r ->observed_equal s post ev rec ->len_aligned post ev ->spendable post ev<=spendable s ev ->
creation_rejected post last ev rec ->value_exit s last ev rec r.
Proof.
intros Flow Prior Len Credit ((Stack & Obs) & Size & Debit).
pose proof(proj1 Stack)as(Ev & Cur & Em & _).
assert(Seen:observed_equal s last ev rec)by exact(fun q Q=>eq_trans(Obs q Q)(Prior q Q)).
pose proof(len_aligned_keep post last ev Len Size)as Align.
destruct Flow as[(v & ->)|(ex & ->)].
- change(launch_result s last ev rec);split;[exact Seen|split;[exact Align|left;split;[exact Ev|split;[exact Cur|lia]]]].
- change(launch_fault s last ev rec);refine(conj Ev(conj Cur(conj Em(conj Seen(conj Align _)))));lia.
Qed.

Lemma creation_tail_result (s post last u mid t:S) ev rec v r:
mapped mid ->frame_record ev ->w2n rec+104<=w2n ev ->create_flow r ->
observed_equal s post ev rec ->len_aligned post ev ->spendable post ev<=spendable s ev ->
state_frame mid=state_frame last ->
evaluate(QFt.after_started,set_var(strlit "started")v(set_locals(locals u)mid))=(r,t) ->
(creation_rejected post last ev rec \/
(v=ValWord(n2w 1) /\launch_result s last ev rec)) ->
value_exit s t ev rec r.
Proof.
intros M Fr Gap Flow Prior Len Credit Frame Tail [Reject|[-> Success]].
- apply(creation_stopped s post t ev rec r Flow Prior Len Credit).
set(x:=set_var(strlit "started")v(set_locals(locals u)mid))in *.
assert(Mx:mapped x)by exact M.
assert(Fl:launch_flow r)by(destruct Flow as[(w & ->)|(ex & ->)];[exact Logic.I|reflexivity]).
assert(Rx:creation_rejected post x ev rec)by(change(creation_rejected post (state_frame mid) ev rec);rewrite Frame;exact Reject).
destruct Rx as(B & Size & Bound).
split;[exact(started_bank_keep x t post ev rec r Mx Fr Gap B Tail Fl)|].
split;[exact(eq_trans(phrase_length _ _ _ _ _ _ _ started_tail_checked Mx Fr Gap (proj1 B) Tail Fl)Size)|].
assert(Static:checked_effects(effect_function neutral_stack_call 1)QFt.after_started=true)by reflexivity.
rewrite(proj2(neutral_stack_phrase _ _ _ ev rec _ _ Static Mx Fr (proj1(proj1 B)) Tail Fl));exact Bound.
- destruct(started_exit (set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)mid)) t r ltac:(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Tail)
as(Exit & w & ->).
change(launch_result s (state_frame t) ev rec);rewrite Exit.
change(launch_result s (state_frame mid) ev rec);rewrite Frame;exact Success.
Qed.
End QbSu.

Module QcB0.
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
Import Qa1S QYc Qbk1 QacC Qbk2 Qjw QdpH Q8M QbSt QbSu QQs QaE0 Qbdd Qa3a QWX QiY QrK QaQV Qas QY QT Qm6 Qav QhB Qdm QnR Qap Qkp QaT QaK Qak QaE Qavc QbT QPS QaL QQ Qa6 Qab Qai QJ Qac Qaa QaQ QN QG QhV.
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

Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).

Theorem creation_generic_result input ctxt s0 k sys lower kb (d h pre u mid t:S) second r ls rt o ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d (creation_body second)h ->state_frame d=state_frame s ->state_frame h=state_frame s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Launch s ->executing_stack_state s ev rec ->create_flow r ->
let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid t r ->
Ready s h pre second ->evaluate(gc_body,en)=(o,mid) ->create_flow o ->
readable_sender_getter en mid ev bs tx msg fence first o ->
observed_equal s pre ev rec ->len_aligned pre ev ->spendable pre ev+2<=spendable s ev ->
value_exit s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl
en Exec Eq Origin Entry At Out Setup Body Flow Get Prior Len Budget.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Via)as Handler.
destruct Setup as(ev0 & rec0 & Fr & Gap & Stack0 & PreStack & Slot & _ & _ & _ & (Current & _) & _ & _ & LivePre & Early & _).
pose proof(proj1 Stack0)as(E0 & C0 & _);pose proof(proj1 Stack)as(Ev & Cur & _).
unfold active_child in E0,Ev;rewrite Ev in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
destruct Get as(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & (Key & pm & Ptr & MsgAt) & Read & Post & Tail & Exit).
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ destruct(proj1 Initial ev (proj1(proj1 Stack)))as(pm0 & addr0 & P0 & A0 & K0 & _).
destruct Current as(pm1 & addr1 & P1 & _ & A1 & B1 & _).
unfold gas_cell in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
rewrite P0 in P1;injection P1 as <-.
rewrite A0 in A1;injection A1 as <-.
rewrite B1 in MsgAt;now injection MsgAt as <-. }
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L & Record & Fields & Zero & Preserve & Transfer).

destruct(creation_getter_credit s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(Obs & Size & Debit).
set(post:=set_var(strlit "sender")val(set_locals(locals x)z))in *.
assert(Seen:observed_equal s post ev rec)by exact(fun q Q=>eq_trans(Obs q Q)(Prior q Q)).
pose proof(len_aligned_keep pre post ev Len Size)as AlignPost.
assert(Credit:spendable post ev+2<=spendable s ev)by(rewrite Debit;exact Budget).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
destruct(contract_allocation h u x z second ls rt val Mh Origin Entry Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
pose proof BeforeAlloc as((_ & _ & (((RM & _) & _) & _) & _) & _).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys Dispatch))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first
Mh ScratchH Origin Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak
Mh ScratchH Origin Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).

pose proof(ex_intro _ more(conj Rp(Ext ca 24 Own)):exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24)as Held.
pose proof(created_key_allocated prior post bs tx msg fence first ca pl rows n bo arr log builder RM Hp Align Held)as Known.
pose proof(path_mapped _ _ _ _ Me Xsite)as Mx.
pose proof(creation_sender_result s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x z last d ca o ls' rt' val addr
(proj1 Mx) Xentry A OriginKey D Sys Dispatch (reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At Post))
U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow State (proj1(proj2 Known)) LocalKey (Transfer ca Safe)
L Held AlignPost Seen Credit Tail)as Result.
destruct Out as[(ex & -> & Err & Back)|(v & w & Return & Started & Back)].
- rewrite Body in Err;injection Err as ->.
change(value_exit s (state_frame t) ev rec (Some(Exception(strlit "EvmErr")ex)));rewrite Back,Exit.
destruct Result as[Reject|[(ex0 & _ & Fault)|(Bad & _)]];[|exact Fault|discriminate Bad].
exact(creation_stopped s post last ev rec _ Flow Seen AlignPost ltac:(lia) Reject).
- rewrite Body in Return;injection Return as ->.
change(value_exit s (state_frame t) ev rec r);rewrite Back.
refine(creation_tail_result s post last u mid w ev rec v r (mapped_preserved _ _ _ _ Body Me) Fr Gap Fl Seen AlignPost ltac:(lia) Exit Started _).
destruct Result as[Reject|[(ex & Bad & _)|(Ok & Good)]];[now left|discriminate Bad|].
injection Ok as ->;now right.
Qed.
End Loss.
End QcB0.

Module QcVi.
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
Import QaLk QYc QacC QcB0 Q8M Qaut QQs QaE0 Qa3a QWX QrK QaQV Qas QT Qm6 QhB Qdm Qap Qkp QaT QbM QaK Qak QaE QPS QaL QQ Qa6 Qab Qai QJ Qac Qaa QN QG QhV.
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

Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).

Theorem creation_guard_result input ctxt s0 k sys lower kb (d h pre u mid t:S) second r ls rt ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d (creation_body second)h ->state_frame d=state_frame s ->state_frame h=state_frame s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Launch s ->executing_stack_state s ev rec ->create_flow r ->
let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid t r ->
Ready s h pre second ->
observed_equal s pre ev rec ->len_aligned pre ev ->spendable pre ev+2<=spendable s ev ->
value_exit s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl
en Exec Eq Origin Entry At Out Setup Prior Len Budget.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Dispatch Via)))as M.
pose proof Setup as(ev0 & rec0 & Fr & _ & Stack0 & ((Ev & Cur & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail & root & stack & _ & _ & hp & _ & _ & Room & Cap & _) & _).
pose proof(proj1 Stack0)as(E0 & C0 & _);pose proof(proj1 Stack)as(Ev0 & Cur0 & _).
unfold active_child in E0,Ev0;rewrite Ev0 in E0;injection E0 as <-;rewrite Cur0 in C0;injection C0 as <-.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Good)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame t=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Run].
- pose proof(eq_trans (eq_trans (Throw ex Fail)Back)(eq_sym Eq))as Same.
assert(R: r=Some(Exception(strlit "EvmErr")ex)).
{ destruct Out as[(e & -> & Err & _)|(v & w & Ok & _)];rewrite Fail in Body;[rewrite Body in Err;injection Err as Equal;now rewrite Equal|rewrite Body in Ok;discriminate Ok]. }
subst r;change(launch_fault s (state_frame t) ev rec);rewrite Same.
refine(conj Ev(conj Cur(conj Emp(conj Prior(conj Len _))))). exact(N.le_trans _ _ _ (N.le_add_r _ _) Budget).
- exact(creation_generic_result s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb d h pre u mid t second r ls rt o ev rec
D Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl Exec Eq Origin Entry At Out Setup Body Flow
(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Run)
Prior Len Budget). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.

End Loss.
End QcVi.

Module Qcon.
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
Import Qbl QiK QbgU QQg QHO QyP QT QmG Qkp QdR QZ Qaq QaC Qb5 QbC QqL Qs5 Qzn QQ QmN QeT Qea Qab QJ Qag QbE QjC QN Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Import QaAm Qbto QbX5 Qaut Qvv QkO Qiu QPx QaK QhV QbD QY Qhk.

Definition initial_bnd f:=arithmetic_reader 5 f ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "stack_pop").
Lemma initial_credit {F}(h t:state 64 F) stmt ev r:
checked_extra_effects (fun _=>false)(effect_function initial_bnd 5)stmt=true ->
mapped h ->frame_record ev ->active_child h ev ->
evaluate(stmt,h)=(r,t) ->launch_flow r ->spendable t ev<=spendable h ev.
Proof.
intros Kind M Fr Ev Run Flow.
set(Q:=fun x:state 64 F=>active_child x ev /\spendable x ev<=spendable h ev).
assert(Same:forall x y,memory_globals y=memory_globals x ->Q x ->Q y).
{ intros x y E;unfold Q,active_child,spendable,cell_nat,gas_cell;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x);auto. }
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(Same x z E)).
refine(proj2(checked_extra_effects_sound _ h Q T _(checked_function_invocation _ _ Q T initial_bnd _ M 5)M (fun _=>false) _ _
Kind h r t(reached_root _ _)(conj Ev(N.le_refl _))Run Flow)).
- intros site f args B Here x p ls rt rr z At (E & I) Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(reached_child _ _ _ _ _ _ At(call_child site x f args p ls rt Here Enter))as Hit.
unfold initial_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+ exact(reader_invocation _ h Q f Ar T M site args Here x p ls rt rr z At (conj E I) Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(charge_credit_call ev _ h M Fr x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Enter Fn)as ->.
exact(Same x z (charge_exception_unchanged (set_locals ls(dec_clock x)) z tag ex (proj1 Mx) Body)(conj E I)).
+ apply bool_decide_spec in Pop;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(operand_credit _ h ev (strlit "stack_pop") M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Enter Qvv.pop_lookup)as ->.
exact(Same x z (pop_exception_memory (set_locals ls(dec_clock x)) z tag ex (proj1 Mx) Body)(conj E I)).
- intros;discriminate.
Qed.
Lemma initial_view_keep {F} stmt (e y o:state 64 F) ev rec r:
checked_extra_effects (fun _=>false)(effect_function initial_bnd 5)stmt=true ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
access_view o ev rec e ->evaluate(stmt,e)=(r,y) ->launch_flow r ->access_view o ev rec y.
Proof.
intros Check M Fe Gap Ie Run Flow.
set(Q:=access_view o ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E _ _ (I & L);split;[exact(rjbL_data o x z ev rec E I)|].
apply(len_aligned_keep x z ev L);now rewrite(f_equal fst E:memory z=memory x). }
refine(checked_extra_effects_sound _ e Q T _(checked_function_invocation _ _ Q T initial_bnd _ M 5)M (fun _=>false) _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold initial_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+ exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At (conj Ix Len) Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(aligned_writer _ e ev rec M Fe Gap site (strlit "charge_gas") args eq_refl Here x p ls rt r0 z At(conj Sx Len) Enter Body Fl)).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(aligned_writer _ e ev rec M Fe Gap site (strlit "stack_pop") args eq_refl Here x p ls rt r0 z At(conj Sx Len) Enter Body Fl)).
- intros;discriminate.
Qed.
End Qcon.

Module QbSv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qcdw QbgU QaAm Qaut QQs Q89 QbX7 Qaur Q46 QrK QcBX QcdA QbwR Qb47 Qas QCJ Qjr QyP QT Qdm Qkp Qaq Qbu QaK Qjf Qcq QaE QqL Qku QaL QQ QeT Qea QJ Qac Qag QN QhV QaaW QYm Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qcon QYc QbnV QacC QPS QaqZ Qaa Qa1S Qab.

Import Qb5a QTu.
Definition after_cost second:=before_mark create_mark(price_tail second).
Definition initial_part second:=before_mark after_cost_mark(creation_prefix second).
Lemma initial_cut second:prefix_target after_cost_mark [] (creation_prefix second)=Some(after_cost second).
Proof. destruct second;reflexivity. Qed.
Lemma initial_checked second:
checked_extra_effects (fun _=>false)(effect_function initial_bnd 5)(initial_part second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.
Lemma after_cost_quiet second:evm_free evm_quiet_fn(after_cost second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.

Theorem creation_early_fault {F}(s h t:state 64 F) second ev rec err:
state_frame h=state_frame s ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
access_view s ev rec s ->evaluate(creation_prefix second,h)=(Some(Exception evm_tag err),t) ->
launch_fault s t ev rec.
Proof.
intros H M Fr Gap View Run.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
pose proof(access_view_data s s h ev rec (f_equal (@memory_globals _)H) View)as Start.
destruct(throwing_prefix_path _ _ _ (initial_cut second) _ _ _ _ _ _ (reached_root _ h) Run)as[Early|(v & last & Init & Site & Body)].
- pose proof(initial_view_keep _ h t s ev rec _ (initial_checked second) Mh Fr Gap Start Early eq_refl)as
(((((Ez & Cz & Em & _) & _) & Obs) & _) & Al).
pose proof(initial_credit h t _ ev _ (initial_checked second) Mh Fr (proj1(proj1(proj1(proj1(proj1 Start))))) Early eq_refl)as Pay.
change(spendable t ev<=spendable(state_frame h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))).
- exfalso;exact(evm_free_sound(after_cost second,v)(proj1(path_mapped _ _ _ _ Mh Site))(after_cost_quiet second)_ _ Body err eq_refl).
Qed.

Lemma creation_initial_normal {F}(s h next:state 64 F) second ev rec:
state_frame h=state_frame s ->mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
access_view s ev rec s ->
caller_path after_cost_mark(price_tail second)next(creation_body second)h ->
access_view s ev rec next.
Proof.
intros H M Fr Gap View To.
destruct(before_mark_frame _ _ _ _ _ To)as(z & Exec & Same).
assert(Id:before_mark after_cost_mark(creation_body second)=initial_part second)
by(destruct second;reflexivity).
rewrite Id in Exec.
pose proof(access_view_data s s h ev rec (f_equal (@memory_globals _)H) View)as Start.
exact(access_view_data s z next ev rec (f_equal (@memory_globals _)(eq_sym Same))
(initial_view_keep _ h z s ev rec None (initial_checked second) M Fr Gap Start Exec Logic.I)).
Qed.
End QbSv.

Module QcB1.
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
Import QaAm QLr Q7v QY Qkp Qaq Qag QN QbD QhV.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fresh_creation_view (s x z:S) hp stop ev rec:
fresh_output x z hp stop ->frame_record ev ->w2n rec+104<=w2n ev ->
access_view s ev rec x ->access_view s ev rec z /\spendable z ev=spendable x ev.
Proof.
intros Out Fr Gap (((St & Obs) & Buf & Arena) & Len).
destruct(creation_site x ev rec 112 Fr Gap St eq_refl)as(_ & _ & _ & Level & Cell).
destruct(fresh_stack x z hp stop ev rec Out Fr Gap x _ Level Cell Buf Arena)as((Sz & _) & Bz & Az & Rec).
pose proof(fresh_slots x z hp stop ev rec Out Fr Gap)as Slots.
split.
2:{ unfold spendable,QbD.cell_nat;rewrite !Slots by lia;reflexivity. }
refine(conj(conj(conj Sz _)(conj Bz Az))(len_aligned_keep x z ev Len(Slots 32 ltac:(lia)))).
intros a W;rewrite <-(Obs a W);destruct W as[[(i & I & ->)|Hi] _].
- exact(Rec i ltac:(lia)).
- apply(fresh_high _ _ _ _ Out);destruct Fr as(L & _);change(scratchStart<=w2n ev)in L;lia.
Qed.
End QcB1.

Module QcVj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbbA QbEi QT QU Q8N QPS QaL QQ Qab QJ Qag QN Qad Qau Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table.
Lemma creation_pair_path (x u:S) mark target k size f args tail:
mapped x ->fills_output k size f args=true ->
mark(output_pair k size f args tail)=false ->
mark(Seq(panLang.Call(Some(None,None))f args)tail)=false ->
caller_path mark target u(output_pair k size f args tail)x ->
exists hp en b ls rt val z mid,
heap_ptr_at x hp /\w2n(heap_next hp size)<=w2n heap_limit /\
(w2n hp<=w2n heap_limit ->w2n hp+w2n size<=w2n(heap_next hp size)) /\
memory en=memory x /\globals en=globals x |+(strlit "heap_ptr",ValWord(heap_next hp size)) /\
memaddrs en=memaddrs x /\be en=be x /\has_word en k hp /\
mapped en /\QJ.entry_call en f args b ls rt /\
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) /\
memory_globals mid=memory_globals z /\
reached(output_pair k size f args tail)x(panLang.Call(Some(None,None))f args)en /\
reached(output_pair k size f args tail)x tail mid /\
caller_path mark target u tail mid.
Proof.
intros M Fill Off1 Off2 Path.
destruct(reserve_binding_path mark target u x k One(strlit "alloc")[panLang.Const size] _ Off1 Path)
as(b & ls & rt & v & y & (vs & A & L & _) & B & More & Visit).
injection A as <-.
assert(Fd:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st y size v(proj1 M)eq_refl B)as(hp & Ptr & Room & Limit & -> & Mem & G) end.
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & Byte & _).
set(en:=set_var k(ValWord hp)(set_locals(locals x)y))in *.
destruct(caller_path_seq_inv _ _ _ _ _ _ More Off2)as(mid & Write & Rest).
destruct(ordinary_call_exit _ _ _ _ _ Write Logic.I)as(ws & p & l & sh & val & z & Args & Look & Run & _ & End).
assert(Tick:clock en<>0).
{ intro Z;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Args,Look,Z in Write;discriminate Write. }
exists hp,en,p,l,sh,val,z,mid.
refine(conj Ptr(conj Limit(conj Room(conj Mem(conj G(conj D(conj Byte(conj _ (conj (path_mapped _ _ _ _ M Visit)(conj _ (conj Run(conj _ (conj _ (conj _ Rest)))))))))))))).
- unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- exists ws;auto.
- rewrite End;reflexivity.
- exact(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _)).
- exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Write)).
Qed.
End QcVj.

Module QcVk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaAm QbnJ Qbk0 QbbA QcB1 QcVj QLr Qbda QY QnR Qap Qaq QbT QPS QaL QQ QJ QN QbD QhV Qad Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table.
Import alignment.
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Lemma creation_pair_view (s x u:S) mark target k size f args tail ev rec:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->access_view s ev rec x ->
fills_output k size f args=true ->
(size=n2w 24 -> Scratch x /\forall hp,heap_ptr_at x hp ->w2n sponge_frontier<=w2n hp) ->
mark(output_pair k size f args tail)=false ->
mark(Seq(panLang.Call(Some(None,None))f args)tail)=false ->
caller_path mark target u(output_pair k size f args tail)x ->
exists mid,reached(output_pair k size f args tail)x tail mid /\
caller_path mark target u tail mid /\access_view s ev rec mid /\spendable mid ev=spendable x ev.
Proof.
intros M Fr Gap View Fill Floor Off1 Off2 Path.
destruct(creation_pair_path x u mark target k size f args tail M Fill Off1 Off2 Path)
as(hp & en & b & ls & rt & val & z & mid & P & Cap & Fit & Mem & Gl & D & B & Key & Me & Enter & Run & Same & At & Visit & Rest).

destruct(proj2(proj2(proj1 View)))as(q & fp & sp & (H & _) & _ & Top & _).
pose proof(heap_fold x hp q P H)as Eq;subst q.
pose proof(Fit Top)as Room.
assert(Out:fresh_output x z hp(heap_next hp size)).
{ destruct(writer_destination en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(e:=set_locals ls(dec_clock en))in *.
refine(writer_fresh x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:heap_ptr_at e(heap_next hp size)).
{ change(heap_ptr_at en(heap_next hp size));unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(salt_cells e z hp val (proj1 Me) Dest _ Run).
change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
change(w2n heap_limit)with scratchStart in Cap;lia.
- destruct(Floor eq_refl)as(Scr & Low).
refine(create_address_frame e z hp (heap_next hp(n2w 24)) val Me _ Ptr ltac:(unfold heap_next;apply aligned_align) (Low hp P) Room Cap Dest Run).
change(Scratch en);unfold keccak_scratch_layout;rewrite Gl,!FLOOKUP_UPDATE;exact Scr.
- destruct(Floor eq_refl)as(Scr & Low).
refine(create2_address_frame e z hp (heap_next hp(n2w 24)) val Me _ Ptr ltac:(unfold heap_next;apply aligned_align) (Low hp P) Room Cap Dest Run).
change(Scratch en);unfold keccak_scratch_layout;rewrite Gl,!FLOOKUP_UPDATE;exact Scr. }
destruct(fresh_creation_view s x z hp _ ev rec Out Fr Gap View)as(V & Debit).
exists mid;refine(conj Visit(conj Rest(conj(access_view_data s z mid ev rec Same V)_))).
unfold spendable,QbD.cell_nat,gas_cell;rewrite(f_equal fst Same:memory mid=memory z);exact Debit.
Qed.
End QcVk.

Module QdpO.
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
Import QpE QaAm QN3 QQg QcBQ Qb6 Qig Qaq Qa1 Qs5 QaL QQ QbO Qab QaJ6 QaN QJ QmK QN SiteEm QG QaF QhV.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Import QcVk QbSl QbnV QbbA QacC Qa1S QaqZ QPS Qaa Q8N.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition expansion_rest (second:bool) :prog 64:=
match price_tail second with
|DecCall _ _ _ _ (Seq _ (Seq _ tail))=>tail
|Seq _ tail=>tail
|_=>panLang.Skip end.
Definition creation_expand second:=
Seq(discard "extend_memory"[RField 1(Var Local(strlit "x"))])(expansion_rest second).
Definition salt_args:list(exp 64):=[Var Local(strlit "saltv");Var Local(strlit "salt")].
Lemma creation_salt_path (s x u:S) second ev rec:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->access_view s ev rec x ->
caller_path ca_mark(ca_node second)u(price_tail second)x ->
exists mid,reached(price_tail second)x(creation_expand second)mid /\
caller_path ca_mark(ca_node second)u(creation_expand second)mid /\
access_view s ev rec mid /\spendable mid ev=spendable x ev.
Proof.
intros M Fr Gap View Path;destruct second.
- exact(creation_pair_view s x u ca_mark (ca_node true)(strlit "salt")(n2w 32)(strlit "u256_to_be32")
salt_args (creation_expand true) ev rec M Fr Gap View eq_refl ltac:(discriminate) eq_refl eq_refl Path).
- exists x;exact(conj(reached_root _ _)(conj Path(conj View eq_refl))).
Qed.

Theorem creation_expansion (start s x u:S) second ev rec:
mapped start ->reached QG.entry_call start(price_tail second)x ->
frame_record ev ->w2n rec+104<=w2n ev ->access_view s ev rec x ->
caller_path ca_mark(ca_node second)u(price_tail second)x ->
exists mid,reached(price_tail second)x(expansion_rest second)mid /\
caller_path ca_mark(ca_node second)u(expansion_rest second)mid /\
access_view s ev rec mid /\spendable mid ev<=spendable x ev.
Proof.
intros M At Fr Gap View Path.
destruct(creation_salt_path s x u second ev rec (path_mapped _ _ _ _ M At) Fr Gap View Path)
as(y & Visit & Tail & V & Pay).
destruct(caller_path_seq_inv _ _ _ _ _ _ Tail eq_refl)as(mid & Expand & Rest).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Hit.
destruct(expansion_view start y mid s ev rec _ M (reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _)) Fr Gap V Expand)
as(_ & W & Low).
rewrite Pay in Low.
exists mid;exact(conj(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Expand))(conj Rest(conj W Low))).
Qed.
End QdpO.

Module QcVl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaAm QbnJ Qbk0 QbbA QcB1 QcVj QLr Qbda QY QnR Qap Qaq QbT QPS QaL QQ QJ QN QbD QhV Qad Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qag.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table.
Import alignment.
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Import QcVk Qa1S QacC Qab QaAe Qbl QbEi QPS.

Definition sat_start (q:prog 64):=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "mstart")]q.
Lemma sat_start_path (x y:S) mark tail:
mapped x ->mark(sat_start tail)=false ->mark tail=true ->
caller_path mark tail y(sat_start tail)x ->memory_globals y=memory_globals x.
Proof.
intros M Off Stop Path.
destruct(reserve_binding_path mark tail y x (strlit "s")One(strlit "sat_word")[Var Local(strlit "mstart")]tail Off Path)
as(b & ls & rt & val & mid & (vs & Args & Look & _) & Run & More & Visit).
pose proof(caller_path_deterministic _ _ _ _ _ _ More(at_mark _ _ _ Stop))as ->.
rewrite(proj1 M)in Look.
exact(arithmetic_reader_sound 5(strlit "sat_word")eq_refl _ _ _ _ Look (set_locals ls(dec_clock x)) mid _ (proj1 M) Run).
Qed.

Definition address_args second:=match ca_node second with
|DecCall _ _ _ _ (Seq(panLang.Call _ _ args)_)=>args|_=>[]end.
Definition address_tail second:=if second:bool then creation_binding true else sat_start(creation_binding false).
Definition address_name(second:bool):=if second then strlit "compute_create2_contract_address" else strlit "compute_contract_address".

Theorem creation_address_view (s x u:S) second ev rec:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->access_view s ev rec x ->
Scratch x ->(forall hp,heap_ptr_at x hp ->w2n sponge_frontier<=w2n hp) ->
caller_path create_mark(creation_binding second)u(ca_node second)x ->
access_view s ev rec u /\spendable u ev=spendable x ev.
Proof.
intros M Fr Gap View Layout Floor Path.
assert(Shape:ca_node second=output_pair(strlit "ca")(n2w 24)(address_name second)(address_args second)(address_tail second))
by(destruct second;reflexivity).
rewrite Shape in Path.
destruct(creation_pair_view s x u create_mark (creation_binding second)(strlit "ca")(n2w 24)
(address_name second)(address_args second)(address_tail second)ev rec M Fr Gap View
ltac:(destruct second;reflexivity)(fun _=>conj Layout Floor)eq_refl eq_refl Path)as(mid & Visit & Tail & V & Pay).
assert(Same:memory_globals u=memory_globals mid).
{ destruct second.
- pose proof(caller_path_deterministic _ _ _ _ _ _ Tail(at_mark create_mark (creation_binding true) mid eq_refl))as ->;reflexivity.
- exact(sat_start_path mid u create_mark (creation_binding false)
(path_mapped _ _ _ _ M Visit)eq_refl eq_refl Tail). }
split;[exact(access_view_data s mid u ev rec Same V)|].
unfold spendable,QbD.cell_nat,gas_cell;rewrite(f_equal fst Same:memory u=memory mid);exact Pay.
Qed.
End QcVl.

Module QbnW.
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
Import QaLk QYc QacC QcB0 Q8M Qaut QQs QaE0 Qa3a QWX QrK QaQV Qas QT Qm6 QhB Qdm Qap Qkp QaT QbM QaK Qak QaE QPS QaL QQ Qa6 Qab Qai QJ Qac Qaa QN QG QhV.
Import QcVi QbSv QaAm QbnV Qaq QTu Q2T Q17.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qb5a QdpO QcVl Qa1S QaqZ QbbI QaAe QNg Qbu Qij Qah QbT Qae Qad QbRT QnR Qdh QKc Qa0B QcB1.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Definition after_expansion_meter (s h:S) second ev rec:Prop:=
forall next x,caller_path after_cost_mark(price_tail second)next(creation_body second)h ->
caller_path ca_mark(ca_node second)x(creation_body second)h ->
caller_path ca_mark(ca_node second)x(price_tail second)next ->
access_view s ev rec next ->access_view s ev rec x /\spendable x ev<=spendable next ev.

Import QYz Qag QY.
Lemma create2_middle (start s h:S) ev rec:
mapped start ->reached QG.entry_call start(creation_body true)h ->
frame_record ev ->w2n rec+104<=w2n ev ->after_expansion_meter s h true ev rec.
Proof.
intros M At Fr Gap next x Early To More View.
pose proof(cut_path_reaches _ _ _ _ _ Early)as First.
destruct(creation_expansion start s next x true ev rec M (reached_trans _ _ _ _ _ _ At First) Fr Gap View More)
as(mid & Visit & Tail & Vm & Paid).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ First Visit)))as Mm.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Tail eq_refl)as(v & Val & Path).
pose proof(sat_start_path (set_var(strlit "msg")v mid)x ca_mark(ca_node true) Mm eq_refl eq_refl Path)as E.
change(memory_globals x=memory_globals mid)in E.
split;[exact(access_view_data s mid x ev rec E Vm)|].
unfold spendable,QbD.cell_nat,gas_cell;rewrite(f_equal fst E:memory x=memory mid);exact Paid.
Qed.

Theorem creation_post_charge (start s h u next pre:S) second ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
mapped start ->reached QG.entry_call start(creation_body second)h ->
Scratch h ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
caller_path after_cost_mark(price_tail second)next(creation_body second)h ->
access_view s ev rec next ->
evaluate(creation_prefix second,h)=(None,pre) ->
readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->
after_expansion_meter s h second ev rec ->
observed_equal s pre ev rec /\len_aligned pre ev /\spendable pre ev<=spendable next ev.
Proof.
intros M At ScratchH Floor Fr Gap Stack Path Early View Exec Ready Middle.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Cut:prefix_target (fun p=>create_mark p ||ca_mark p) [] (creation_body second)=Some(ca_node second))
by(destruct second;reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ Path Cut ltac:(destruct second;reflexivity))as(x & To & Rest).
assert(Cut2:prefix_target (fun p=>ca_mark p ||after_cost_mark p) [] (creation_body second)=Some(price_tail second))
by(destruct second;reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ To Cut2 ltac:(destruct second;reflexivity))as(y & To2 & More).
pose proof(caller_path_deterministic _ _ _ _ _ _ To2 Early)as ->.
destruct(Middle next x Early To More View)as(Vx & Paid).
pose proof(cut_path_reaches _ _ _ _ _ To)as Site.
assert(Layout:Scratch x).

{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
assert(Q:keeps_key(strlit "keccak_st")after_keccak_init(creation_body second)=true /\
keeps_key(strlit "keccak_pad")after_keccak_init(creation_body second)=true)
by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(reached_keeps_key _ _ Cs _ h _ x(proj1 Mh)(proj1 Q)Site))as A.
pose proof(proj2(reached_keeps_key _ _ Cp _ h _ x(proj1 Mh)(proj2 Q)Site))as B.
unfold keccak_scratch_layout;rewrite A,B;exact ScratchH. }

destruct(before_mark_frame _ _ _ _ _ To)as(prior & Prior & Same).
assert(Id:before_mark ca_mark(creation_body second)=creation_cut true second)by(destruct second;reflexivity).
rewrite Id in Prior.
destruct Ready as(ev0 & rec0 & _ & _ & Stack0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & PriorLive & _).
pose proof(proj1 Stack0)as(E0 & C0 & _);pose proof(proj1 Stack)as(Ev & Cur & _).
unfold active_child in E0,Ev;rewrite Ev in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
assert(Low:forall hp,heap_ptr_at x hp ->w2n sponge_frontier<=w2n hp).
{ intros hp P.
pose proof(PriorLive prior Prior)as((_ & _ & (Ix & _) & _) & _).
destruct(lookup_layout_exists prior _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(q & old & fresh & warm & (H & _ & _ & T & F & A & Top & FH & _) & _).
unfold heap_ptr_at in H;rewrite(f_equal globals Same:globals prior=globals x)in H.
pose proof(heap_fold x hp q P H)as Eq;subst q;clear - Floor T F A Top FH;lia. }
destruct(creation_address_view s x u second ev rec (path_mapped _ _ _ _ Mh Site) Fr Gap Vx Layout Low Rest)
as((((_ & Obs) & _) & Al) & Cost).
destruct(before_mark_frame _ _ _ _ _ Path)as(z & Normal & End).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as <-.
change(observed_equal s (state_frame pre) ev rec /\len_aligned (state_frame pre) ev /\
spendable(state_frame pre) ev<=spendable next ev).
rewrite End;refine(conj Obs(conj Al _));change(spendable u ev<=spendable next ev);lia.
Qed.
End QbnW.

Module Qb5b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa0B QKV QbnJ Qbk0 QbRW QbRT QYc QaUO QbD2 QbkZ QbAe QaqX QRO QQs Qak4 Q89 QaqZ QavA QiY QUC Qa29 QbnI Qaur Q46 QrK Q9X Qas QY QYz QT Qah QU Qkz Qav QfD Qdm Qap QaT QZ Qaq Qaj QaK Qcq Qak QaE Qi5 Qlo Qavc QbT QPS QbC Qku QQ Qa6 QeT QJI Qab Qai Qan QJ Qac Qaa Qij QN QG QhI Qao Qay.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbSm Qbdc.
Import QaL Qag Qa8 QcVf QcVg Qa1S QacC QaqX QaqZ QaUO QNg Qbu QTu QKV Q7v.
Import QcVh QbnV Qb5a QbnW QbbI QbSl QaAe QbEi Q8N QaAm Qkp Qa1 QY QbD QhV QYz.
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem creation_account_meter input ctxt s0 k sys h ev rec lower kb:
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
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->

placed_frame_buffer s ev ->guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
after_expansion_meter s h false ev rec.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack
Buffer Arena Init next x Early To More View.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as At.
assert(Cut:prefix_target (fun p=>ca_mark p ||account_mark p) [] (creation_body false)=Some creation_account_node)
by reflexivity.
destruct(split_before_stop _ _ _ _ _ _ _ To Cut eq_refl)as(y & ToY & Bind).
assert(First:prefix_target (fun p=>account_mark p ||after_cost_mark p) [] (creation_body false)=Some(price_tail false))
by reflexivity.
destruct(split_before_stop _ _ _ _ _ _ _ ToY First eq_refl)as(z & ToZ & Rest).
pose proof(caller_path_deterministic _ _ _ _ _ _ ToZ Early)as ->.
destruct(caller_path_seq_inv _ _ _ _ _ _ Rest eq_refl)as(mid & Extend & DecMsg).
pose proof(reached_trans _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Early))as Visit.
destruct(expansion_view start next mid s ev rec [RField 1(Var Local(strlit "x"))] M0
(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _)) Fr Gap View Extend)as(Mm & Vm & Paid).
destruct(caller_path_dec _ _ _ _ _ _ _ _ DecMsg eq_refl)as(v & ReadMsg & Last).
pose proof(caller_path_deterministic _ _ _ _ _ _ Last(at_mark account_mark creation_account_node (set_var(strlit "msg")v mid)eq_refl))as Eq.
destruct(reserve_binding_path ca_mark(ca_node false)x y (strlit "a")One(strlit "get_account")[from_target](ca_node false)eq_refl Bind)
as(p & ls & rt & val & out & Entry & Run & Final & _).
pose proof(caller_path_deterministic _ _ _ _ _ _ Final(at_mark ca_mark(ca_node false)(set_var(strlit "a")val(set_locals(locals y)out))eq_refl))as End.
pose proof(creation_getter_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb
D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack Buffer Arena Init y p ls rt val out ToY Entry Run)as(LiveOut & Keep).
assert(High:forall q,w2n rec<=w2n q ->memory x q=memory mid q)by(intros q Bound;rewrite End;change(memory out q=memory mid q);rewrite(Keep q Bound),Eq;reflexivity).
pose proof Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Slots:forall i,i<=192 ->gas_cell x ev i=gas_cell mid ev i).
{ intros i Bound;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ unfold spendable,QbD.cell_nat;rewrite !Slots by lia;exact Paid. }
destruct Vm as(((St & Obs) & Bf & Ga) & Len).
refine(conj(conj(conj _ _) _)(len_aligned_keep mid x ev Len(Slots 32 ltac:(lia)))).
- rewrite End;exact(proj1(proj2(proj1(proj1 LiveOut)))).
- intros q W;rewrite <-(Obs q W);apply High;destruct W as[[(i & I & ->)|Hi] _];[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- rewrite End;exact(proj2 LiveOut).
Qed.
End Loss.
End Qb5b.

Module Qb5c.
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
Import QaLk QYc QacC QcB0 Q8M Qaut QQs QaE0 Qa3a QWX QrK QaQV Qas QT Qm6 QhB Qdm Qap Qkp QaT QbM QaK Qak QaE QPS QaL QQ Qa6 Qab Qai QJ Qac Qaa QN QG QhV.
Import QcVi QbSv QaAm QbnV Qaq QTu Q2T Q17 QbnW QbT Qavc Qav.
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

Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).

Theorem creation_outcome_meter input ctxt s0 k sys lower kb (d h t:S) second r ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d (creation_body second)h ->state_frame d=state_frame s ->state_frame h=state_frame s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Launch s ->executing_stack_state s ev rec ->create_flow r ->
frame_record ev ->w2n rec+104<=w2n ev ->access_view s ev rec s ->
(forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Ready s h pre second) ->
(second=false ->after_expansion_meter s h false ev rec) ->
evaluate(creation_body second,h)=(r,t) ->value_exit s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl
Fr Gap View Setup Suffix Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Dispatch Via)))as M.
destruct(creation_run h t second r M Fl Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & _ & Path & Entry & At & Out)].
- destruct Fl as[(v & ->)|(e & ->)].
+ assert(Cut:prefix_target create_mark [] (creation_body second)=Some(creation_binding second))
by(destruct second;[exact create2_cut|exact create_cut]).
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x & last & Path & _).
destruct(before_mark_frame _ _ _ _ _ Path)as(z & Normal & _).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+ assert(Ms:mapped s)by(change(mapped(state_frame s));rewrite <-E;exact M).
exact(creation_early_fault s h t second ev rec ex E Ms Fr Gap View Early).
- destruct(before_mark_frame _ _ _ _ _ Path)as(z & Normal & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as <-.
assert(Act:active_child h ev)by(change(active_child(state_frame h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(creation_charge_site h u second ev M Fr Path Act)as(next & Tail & Early & Visit & V & Pay).
pose proof(Setup pre Exec)as Ready0.
pose proof(creation_initial_normal s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys Dispatch))as Scratch.
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Via))as AtH.
assert(Middle:after_expansion_meter s h second ev rec).
{ destruct second;[exact(create2_middle start s h ev rec M0 AtH Fr Gap)|exact(Suffix eq_refl)]. }
destruct(creation_post_charge start s h u next pre second ev rec bs pl rows n bo arr tx log buf address msg fence first lo
M0 AtH ScratchH Floor Fr Gap Stack Path Early Start Exec Ready0 Middle)as(Seen & Len & Cost).
change(spendable next ev+12000<=spendable(state_frame h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Budget:spendable pre ev+2<=spendable s ev)by lia.
exact(creation_guard_result s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb d h pre u mid t second r ls rt ev rec
D Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl Exec Eq Path Entry At Out Ready0 Seen Len Budget).
Qed.
End Loss.
End Qb5c.

Module Qb5d.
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

Import Qbqy QBn QEO QbAv Qa0H Qaut QbSk QauX QEf QTN Qs3 QqJ Q89 Qp5 Qb46 Qb49 QWX QrK Qgu Qas QT Qap QaT Qfm Qbf QbF QcY Qaj QaK Qeq QaE Qp9 Qb1 Qku QbA QQ QaR Qa6 QdF Qab Qai QaN Qer QJ Qac Qaa QN QrS QG QaF Qaz Qay.
Import Qb5b Qb5c Qa3a Q1g Q8M QaQV QacC QbnW QaAm Qjf QzI.
Import Qdm Qcq Qkp QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem launch_outcome lower input ctxt s0 k sys x kb en ev rec (b:word 8) h z r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->
Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
G x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
guest_arenas x ->List.In(w2n b)[240;241;242;244;245;250] ->
reached frame_iteration (dec_clock x) frame_dispatch_call en ->
placed_frame_buffer x ev ->state_frame en=state_frame x ->
executing_stack_state x ev rec ->len_aligned x ev ->
reached frame_dispatch_call en (function_body(opcode_decl(w2n b))) h ->
state_frame h=state_frame en ->evaluate(function_body(opcode_decl(w2n b)),h)=(r,z) ->
match r with
| Some(panSem.Return _) =>launch_result en z ev rec
| Some(Exception tag _) =>tag=strlit "EvmErr" ->launch_fault en z ev rec
| _ =>True
end.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Old Layout Arena Bytes Inside Buffer Frame Live Aligned Hit H Body.
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(reached_trans _ _ _ _ _ _ Path (buffer_prefix_reached head x Pr))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).

destruct(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) x eq_refl Joint)as(Ix & (child & cur & aa & ak & Fr & Small & Gap & (E' & R' & _) & L) & _).
pose proof(proj1 Live)as(E & R & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj(proj2(proj1(proj2 Gx)))(proj1(proj2 Read))):
paid_tables bs pl rows n bo arr tx log buf msg fence first x)as Seed.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in Sys,U,P,Layout.
destruct(List.in_dec N.eq_dec (w2n b)[241;242;244;250])as[Kind|Other].
2:{ assert(Cre:exists second,opcode_decl(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ cbn[List.In]in Bytes,Other.
assert(Two:w2n b=240 \/w2n b=245)by intuition congruence.
destruct Two as[->| ->].
- exists false;reflexivity.
- exists true;reflexivity. }
destruct Cre as(second & Op).
rewrite Op in Hit,Body.
rewrite Equal in Sep,Bank.
pose proof(readable_same bs tx msg fence first x (dec_clock x) eq_refl Read)as TickRead.
pose proof(storage_layout_frame _ x (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(reached_readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia) KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx))) TickRead (proj1(proj1 Old)))as Setup.
pose proof(reached_trans _ _ _ _ _ _ Iter Inside)as Disp.
assert(Out:create_flow r ->value_exit (dec_clock x) z ev rec r).
{ intro Flow.
refine(creation_outcome_meter (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower kb en h z second r ev rec D Sys Disp Hit Frame (eq_trans H Frame) U P Time ltac:(lia)
Order Before After TickLayout TickRead Live Flow Fr Gap
(conj(conj(conj Live(fun _ _=>eq_refl))(conj Buffer Arena))Aligned)
(fun pre Exec=>Setup en second h pre None Inside Frame Hit(eq_trans H Frame)Exec Logic.I) _ Body).
intro Is;subst second.
exact(creation_account_meter x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys h ev rec lower kb D Sys (reached_trans _ _ _ _ _ _ Disp Hit) U P Time ltac:(lia)
Order Before After Layout (path_mapped _ _ _ _ (Mx:mapped(dec_clock x)) (reached_trans _ _ _ _ _ _ Inside Hit))
(eq_trans H Frame) Seed (proj1 Read ev E) Fr Gap Live Buffer Arena Init). }
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(launch_result (state_frame en) z ev rec);rewrite Frame;exact(Out(or_introl(ex_intro _ value eq_refl))).
- intro Tag;subst tag;change(launch_fault (state_frame en) z ev rec);rewrite Frame;exact(Out(or_intror(ex_intro _ err eq_refl))). }
cbn[List.In]in Kind.
destruct(List.in_dec N.eq_dec (w2n b)[241;242])as[Value|Quiet].
{ cbn[List.In]in Value.
pose proof(value_launch x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower h (w2n b) ev rec kb z r D Sys
(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Inside Hit)) U P Time ltac:(lia) Order
ltac:(intuition congruence) (eq_trans H Frame) Before After Buffer Arena Fr Gap Live Layout Init Seed
(proj1 Read ev E) KeyGap Aligned Body)as Out.
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(launch_result (state_frame en) z ev rec);rewrite Frame;exact(Out(or_introl(ex_intro _ value eq_refl))).
- intro Tag;subst tag;change(launch_fault (state_frame en) z ev rec);rewrite Frame;exact(Out(or_intror(ex_intro _ err eq_refl))). }
cbn[List.In]in Quiet.
pose proof(priced_outcome x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower h (w2n b) z r ev rec kb D Sys
(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Inside Hit)) U P Time ltac:(lia) KeyGap Order
ltac:(intuition congruence) (eq_trans H Frame) Body Before After Buffer Arena Mx Fr Gap Live Layout Init Seed Aligned)as Out.
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(launch_result (state_frame en) z ev rec);rewrite Frame;exact Out.
- intro Tag;change(launch_fault (state_frame en) z ev rec);rewrite Frame;exact(Out Tag).
Qed.
End Cleanup.
End Qb5d.

Module QcB2.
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

Import Qbqy QBn QEO QbAv Qa0H Qaut QbSk QauX QEf QTN Qs3 QqJ Q89 Qp5 Qb46 Qb49 QWX QrK Qgu Qas QT Qap QaT Qfm Qbf QbF QcY Qaj QaK Qeq QaE Qp9 Qb1 Qku QbA QQ QaR Qa6 QdF Qab Qai QaN Qer QJ Qac Qaa QN QrS QG QaF Qaz Qay.
Import Qb5b Qb5c Qa3a Q1g Q8M QaQV QacC QbnW QaAm Qjf QzI.
Import Qb5d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Definition paid_funded_steps (Extra:state 64 HostMemory.HostMemory->Prop) lower:Prop:=
forall cut,lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) cut ->past_meter head cut ->
cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
funded_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head cut).

Theorem paid_funding_sound (Extra:S->Prop) lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->
(forall x,Extra x ->G x /\readable_launcher bs tx msg fence first x /\
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb) ->
paid_funded_steps Extra lower ->
launch_funded_steps start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads & Next);split;[exact Heads|].
intros Seen;pose proof(Next Seen)as Rest;split;[|exact Rest].
intros prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS Bytes.
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
destruct(Earlier x Pr On Above)as(Sep & _ & Joint).
destruct(Extract x (proj1(Heads x Pr On Above)))as(Gx & Read & Old & kb & Layout).
pose proof(reached_trans _ _ _ _ _ _ Path (buffer_prefix_reached head x Pr))as Visit.
refine(activation_meter_event start x y base credit j pc b M (reached_trans _ _ _ _ _ _ Sys Visit) On Run Bank Arena Meter Limit Work NC Pc Fetch Bytes _).
intros en u root stack ev rec tail Caller Inside Buffer Frame TimeU Nest Cs Live Aligned Fe Call h z r Hit H Body TimeZ.
exact(launch_outcome start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x kb en ev rec b h z r D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order
Pr On Sep Bank Joint Gx Read Old Layout Arena Bytes Inside Buffer Frame Live Aligned Hit H Body).
Qed.
End Cleanup.
End QcB2.

Module QbAz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa0H QQJ QaB0 QbeV QTN QS0 Qr8 QqJ QzI Qavd QTm QC8 Qgu QY QaT Qfm Qbf QbF QcY Qaj Qdl Qb1 QbA QdF QbO QsZ QaN Qer Qi0 QN Qam QrS QaF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition log_conflict (s:S):Prop:=
exists ev rec tail,current_chain s ev rec tail /\exists l data cap p r b len,
gas_cell s ev 88=panSem.Word l /\gas_cell s l 0=panSem.Word data /\
gas_cell s l 16=panSem.Word(n2w cap) /\cap<dimword 64 /\w2n data<scratchStart /\
List.In(p,r)tail /\relocated_segment s p b len /\~segment_apart data (8*cap) b len.

Definition packet_cases (s t:S) j:Prop:=
log_pending s t j bs tx \/
(~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\~short_stack_at s b /\160<=w2n b<=164 /\log_conflict s).

Lemma packet_pending_cases (s t:S) j:
Good s ->Head s ->funded_pending s t j ->
~handled_log_step s t j bs pl rows n bo arr tx log buf address msg fence first lo ->
~handled_account_step s t j bs tx ->
packet_cases s t j.
Proof.
intros Logs (_ & _ & Tail) [Done|(NC & pc & b & Pc & Fetch & NE & NS & W)] NoLog NoAct.
{ left;now left. }
destruct(classical_dec(160<=w2n b<=164))as[Range|Off].
- right;refine(conj NC(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch(conj NE(conj NS(conj Range _)))))))).
destruct(classical_dec(log_conflict s))as[C|C];[exact C|].
exfalso;apply NoLog;split;[exact NC|exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact Range|right]]]].
set(en:=frame_call_state(before_selection s)pc).
apply(active_packet_prepared en bs pl rows n bo arr tx log buf address msg fence first lo
(proj1(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Logs))).
intros ev rec tail (E & K & Ch).
assert(Chain:current_chain s ev rec tail)by
exact(conj E(conj K(spill_chain_memory en s _ _ _ eq_refl Ch))).
split.
+ change(log_tail_apart s ev tail).
intros l data cap Slot Data Cap Small Low p r base len In Rel.
destruct(classical_dec(segment_apart data (8*cap) base len))as[A|A];[exact A|].
exfalso;apply C;exists ev,rec,tail;split;[exact Chain|].
exists l,data,cap,p,r,base,len;exact(conj Slot(conj Data(conj Cap(conj Small(conj Low(conj In(conj Rel A))))))).
+ exact(tail_separated_frame s en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Tail ev rec tail Chain)).
- left;right;split;[exact NC|exists pc,b].
refine(conj Pc(conj Fetch(conj NE(conj NS _)))).
assert(Reject:~((w2n b=49 \/w2n b=63 \/w2n b=59) \/w2n b=60 \/
(w2n b=71 /\selfbalance_ready (frame_call_state(before_selection s)pc) bs tx))).
{ intro H;apply NoAct;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch H))]. }
split.
+ apply log_partition;[apply funded_writer_byte;[exact W|..];tauto|exact Off].
+ intros Eq Ready;apply Reject;right;right;split;[exact Eq|intros ev Act;exact(Ready ev Act)].
Qed.

Definition packet_at_cut:Prop:=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut ->
metered_head x ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->
packet_cases (dec_clock x)y j ->Head y /\banked_buffer_head start y.

Lemma packet_at_cut_sound:
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->Good x) ->
packet_at_cut ->funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Earlier Step x y j Pr On Run Next Time Meter Sep Bank Work Pending ExLog ExAct.
apply(Step x y j Pr On Run Next Time Meter Sep Bank Work).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
exact(packet_pending_cases _ _ _ (log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo
x (dec_clock x) eq_refl (Earlier x Pr On ltac:(lia))) Sep Pending ExLog ExAct).
Qed.
End Boundary.
End QbAz.

Module Qb5e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi QEO Qa0H QcUY QaB0 QTN Qr8 Qs3 QcB2 Qp5 QsA QFo QWX QrK Qas QU QMy QaT Qbf QbF QaK QIH Qb1 QbA QaR QbO QjA Qer QJ QPZ QN QbD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Import QbAz QS0.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (read_head (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first).
Definition pending_reads (head:state 64 HostMemory.HostMemory) lower:Prop:=
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->clock b=lower ->read_origin head a b ->~simple_root_finish a ->
~has_word b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->clock b=lower ->read_origin head a b ->RH a ->~read_memory_code a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->(w2n op=71 ->~selfbalance_ready a bs tx) ->
(~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~indexed_opcode_case a op ->~priced_stack_at a op ->List.In(w2n op)after_logs ->
(forall ev,active_child a ev ->cell_nat a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~warm_dispatch_case a op ->~priced_stack_at a op ->List.In(w2n op)after_logs ->W b)).

End Residual.

Section Snapshot.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(bs pl rows n bo arr tx log buf msg fence first packet address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Earlier:=(earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo).

Definition snapshot_steps (Extra:S->Prop) lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->past_meter head cut ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->Extra x) /\
((forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->Extra x) ->
packet_at_cut start head cut bs pl rows n bo arr tx log buf address msg fence first lo /\
pending_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head cut).

Theorem snapshot_funding (Extra:S->Prop) lower cell dir floor stop:
(forall x,Extra x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo /\
exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
snapshot_steps Extra lower ->
paid_funded_steps start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros Extract Steps cut Le Prior Past.
destruct(Steps cut Le Prior Past)as(Snap & Next).
split.
- intros x Pr On Time.
pose proof(Snap x Pr On Time)as X.
destruct(Extract x X)as(G & Targets & _ & kb & _ & Key & Layout).
exact(conj X(conj(conj(proj2(proj1(proj2 G)))(proj1 Targets))
(layout_head_cache start x bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout))).
- intros _;destruct(Next Snap)as(Packet & Finish & Dispatch).
refine(conj (packet_at_cut_sound start head cut bs pl rows n bo arr tx log buf address msg fence first lo _ Packet)(conj Finish _)).
{ intros x Pr On Time;exact(proj1(proj2(proj2(Extract x(Snap x Pr On Time))))). }
intros a b op Hit Fetch Run Time Origin Read Mem Ne49 Ne63 Ne59 Ne60 Self NoLog.
assert(Off:~(160<=w2n op<=164)).
{ intro Range;apply(NoLog Range).
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Extract x(Snap x Pr On ltac:(lia)))as(_ & _ & Good & _).
exact(proj1(proj1(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x a Frame Good))). }
destruct(Dispatch a b op Hit Fetch Run Time Origin Read Mem Ne49 Ne63 Ne59 Ne60 Self)as(Ix & Warm).
split.
+ intros A B C D E I;exact(Ix A B C D E(log_partition _ I Off)).
+ intros I A B C D E In;exact(Warm I A B C D E(log_partition _ In Off)).
Qed.
End Snapshot.
End Qb5e.

Module QbAA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi QEO QaL7 Qr8 Qs3 QsA QFo QWX QbX0 Qb5e Qas QY QT QU Qap QaT Qbf QbF QaK QIH Qb1 QbA QaR Qa6 QbO QjA Qai Qer QJ QPZ QN QG QbD Qgo.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (read_head (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first).
Definition boundary_reads (codes:list N) (head:state 64 HostMemory.HostMemory) lower:Prop:=
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->clock b=lower ->read_origin head a b ->~simple_root_finish a ->
~has_word b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->clock b=lower ->read_origin head a b ->RH a ->~read_memory_code a(w2n op) ->List.In(w2n op)codes ->
(~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~indexed_opcode_case a op ->~priced_stack_at a op ->
(forall ev,active_child a ev ->cell_nat a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~warm_dispatch_case a op ->~priced_stack_at a op ->W b)).

End Residual.

Definition after_self_reads:list N:=[84;85;93;240;241;242;244;245;250;255].

Theorem boundary_reads_self input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
transaction_fields_after_record x tx /\readable_launcher bs tx msg fence first x) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_self_reads head edge ->
pending_reads bs pl rows n bo arr tx log builder msg fence first head edge.
Proof.
intros D start main builder Sys Path U P Time Floor Order Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem _ _ _ _ _.
assert(Act:w2n op=71 ->read_head bs pl rows n bo arr tx log builder msg fence first b).
{ intro Code.
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Fields & Targets).
unfold w2w in Fetch;rewrite Code in Fetch.
refine(self_read_site input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Path Hit U P Time Floor Order _ (readable_same bs tx msg fence first x a Frame Targets) Funding Read Fetch Run).
apply(transaction_field_floor_frame x a tx Fields);intros spec I;unfold gas_cell;now rewrite(f_equal (@memory 64 _) Frame:memory a=memory x). }
split.
- intros A B C E F0 [Eq|Rest] Stack;[exact(proj1(Act(eq_sym Eq)))|].
exact(proj1(Dispatch a b op Hit Fetch Run End Origin Read Mem Rest) A B C E F0 Stack).
- intros Ix A B C E F0 [Eq|Rest];[exact(proj2(Act(eq_sym Eq)))|].
exact(proj2(Dispatch a b op Hit Fetch Run End Origin Read Mem Rest) Ix A B C E F0).
Qed.
End QbAA.

Module Qcoo.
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
Import QaJv QbwC QT QU Qee QfD QaT Qaq QaK Qa4 Qlo QQ QbO QaN QJ Qac Qag Qlp QmC QN QEg QaF Qjt.
Import Qay4 QaDe.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Lemma simple_peers_cell_dispatch {F} main(start a out:state 64 F)ev rec op addr bs pl rows n bo arr tx log builder msg fence first:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
handler_outside ev rec addr ->
let Q:=peers_effect bs pl rows n bo arr tx log builder msg fence first a in
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
Q y /\cellP y ev rec addr(memory a addr)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->Q out /\active_child out ev /\memory out addr=memory a addr.
Proof.
intros Byte Site Fetch M Fe Gap Low Hand Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x /\cellP x ev rec addr(memory a addr) ->Q y /\cellP y ev rec addr(memory a addr)).
{ intros x y SF (I & St);split;[exact(peers_restore bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(cellP_data x y ev rec addr _ (f_equal (@memory_globals _) SF) St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z /\cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(I & ((E & _) & _) & _ & Same).
exact(conj(peers_restore bs pl rows n bo arr tx log builder msg fence first a z (set_locals(locals a)z) eq_refl I)(conj E Same)).
- destruct(Act z _ Run eq_refl)as(Qz & ((Ez & Cz & Bz & Sz) & _) & _ & Same).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
destruct(exception_frame_keys entry u ev rec err v [strlit "ev"] eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(KeysEv & Keep).
split.
2:{ split.
- unfold active_child;rewrite(f_equal globals End:globals out=globals u),KeysEv by(now left);exact Ez.
- rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same. }
apply(peers_restore bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(peers_low bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+ intros key I;apply Keys;apply in_or_app;now left.
+ intros loc Hi;apply Words;lia.
Qed.
End Qcoo.

Module Qbe8.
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
Import Qaw QFM QY QT QU QyD QZ QaE Qfx QQ QbL Qia QkB Qbh QaH QN Qam Qar QaoJ QaJ Qad Qbe QaS.
Import Qay4 Qfy Qa9 Qaz Qa2 Qac Qa3 Qb2 Qd4.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Lemma read_peers_region {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp reg len:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
message_table_regions bs pl rows n bo arr tx log builder fence first reg len ->
w2n bs+80<=w2n reg ->w2n reg+len<=w2n tx ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n reg \/w2n reg+len<=w2n a) ->memory t a=memory s a) ->
read_peers s t bs tx msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & W & Group & _)
H D B Own Before After Keep base off P.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold gas_cell;apply Keep;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(truncate_row_segments s t h r Tr D B).
pose proof(peer_location s bs tx msg old fresh warm base off h r hp _ Bl Tx W Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b size Seg)as(_ & _ & End).
pose proof(proj2(proj1 Group r I)reg len b size Own Seg)as Apart.
unfold contained_word in Cell;unfold segment_apart in Apart;apply Keep;lia.
Qed.

Lemma read_peers_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t (w2n buf)52 ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
read_peers s t bs tx msg.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp & old & fresh & warm & H & _).
refine(read_peers_region s t bs pl rows n bo arr tx log builder msg fence first hp buf 64 RM H D B _ Low High _).
- left;apply active_key_region.
- intros a End Away;apply W;lia.
Qed.
End Qbe8.

Module QdpP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QFM Qccl QbRN QaQR Qas QY QT QU QpJ QaE QQ Qab QJ Qg2 QaGz Qhr QaH QN QG Qaz QaJ.
Import Qay4 QaSI Qbe8 Qfx.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem transient_journal_peers {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->floored_rows s bs pl rows n bo arr tx rowfloor log kbuf address (BuilderKeyBuffer buf) msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 64=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
((exists value,has_word s(strlit "value")value /\reached QG.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(function_body guestFn_jdel)s /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
read_peers s t bs tx msg.
Proof.
intros Ms (prior & (rn & N & _ & D & _ & R & O & _) & _) Before After Slot T K Cases Post.
set(owns:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
assert(Own:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame QG.entry_call start s t hp log tab (block_key_address bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(read_peers_trans s en t bs tx msg
(read_peers_region s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp log journal_bytes R H De Be Own Before After (fun a E Gap=>Jf a (or_introl E) ltac:(lia))) _).
refine(read_peers_trans en fin t bs tx msg _ (read_peers_frame fin t bs tx msg Ft)).
refine(transient_mutation_peers en fin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(Build_record_table 64 52 56 8) tab rv Pen (runtime_msg_state_frame t fin _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Ft) Post)
ltac:(cbn;auto 10) eq_refl Se (path_mapped _ _ _ _ Ms AtE) Te _).
left;exists (block_key_address bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jdel_writer_frame QG.entry_call start s t hp log tab (block_key_address bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(read_peers_same s t bs tx msg (f_equal fst Same) Dom Byte).
+ destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(read_peers_trans s en t bs tx msg
(read_peers_region s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp log journal_bytes R H De Be Own Before After (fun a E Gap=>Jf a (or_introl E) ltac:(lia))) _).
refine(read_peers_trans en fin t bs tx msg _ (read_peers_frame fin t bs tx msg Ft)).
refine(transient_mutation_peers en fin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(Build_record_table 64 52 56 8) tab rv Pen (runtime_msg_state_frame t fin _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Ft) Post)
ltac:(cbn;auto 10) eq_refl Se (path_mapped _ _ _ _ Ms AtE) Te _).
now right.
Qed.
End QdpP.

Module QdpQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qay4 QFl QdpP Qbwy Qas QU QB2 QsY QpJ QkO QaE QQ Qhk Qaf Qan Qbp4 QJ Qg2 QaH QN QG Qaz Qau Q7b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem transient_tail_peers {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word u(strlit "k")(block_key_address bs) ->
floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->read_peers u t bs tx msg.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(read_peers_trans u en _ bs tx msg (read_peers_frame u en bs tx msg eq_refl) _).
refine(read_peers_trans en z _ bs tx msg _ (read_peers_frame z (empty_locals(set_locals(locals u)z)) bs tx msg eq_refl)).
refine(transient_journal_peers start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _ (runtime_msg_state_frame (empty_locals(set_locals(locals u)z)) z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qhk.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;exact(conj Visit Body).
Qed.
End QdpQ.

Module QdpR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbP Qbl QaA Qay4 Qbe8 Qaw QFl QaDQ Qa1N QaKD QdpQ Qdy Qas QT QU Qod QcS QnR QpJ Qlu QkO QaE QQ Qa6 Qat Qab Qyp Qhk QJ Qg2 Qaa QaH QN Qa7 QG Qaz Qbv QzP Qad Qae.
Import Quj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Theorem transient_peers {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->read_peers e t bs tx msg.
Proof.
intros builder P M0 At (Early & _) KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(QkO.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
pose proof(returning_storage_key_is_buffer (set_locals ls1(dec_clock e)) z1 (block_key_address bs) v1 C Sk ltac:(pose proof(w2n_lt tx);lia) Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(key_buffer_rows e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W Rows). }
pose proof(read_peers_key e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia)
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W R)as Pair2.
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with |-read_peers _ ?last _ _ _=>
pose proof(runtime_msg_state_frame last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;
refine(read_peers_trans e t2 last bs tx msg _ (read_peers_frame t2 last bs tx msg eq_refl)) end.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(read_peers_trans e x2 t2 bs tx msg Pair2 _).
exact(transient_tail_peers start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) Before After K2 R2 Ey Tables2).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(store_eval_frame _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(heap_next h(n2w 32)));lia. }
set(stop:=heap_next h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(rows_heap_step x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,heap_next;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with |-read_peers _ ?last _ _ _=>
pose proof(runtime_msg_state_frame last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;
refine(read_peers_trans e t4 last bs tx msg _ (read_peers_frame t4 last bs tx msg eq_refl)) end.
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
refine(read_peers_trans e x2 t4 bs tx msg Pair2 _).
refine(read_peers_trans x2 x5 t4 bs tx msg _ _).
+ pose proof R2 as(_ & (_ & _ & _ & _ & _ & RM2 & _) & _).
pose proof R5 as(_ & (_ & _ & _ & _ & _ & RM5 & _) & _).
refine(read_peers_region x2 x5 bs pl rows n bo arr tx log builder msg fence first h log journal_bytes RM2 _ (eq_trans D5 D4') (eq_trans B5 B4) ltac:(left;left;right;right;right;left;right;split;reflexivity) Before After (fun a E _=>Keep a E)).
unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ exact(transient_tail_peers start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QdpR.

Module QcB3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qht QdZ Qbl QaJv QaVy QFM Qa5D QJb QVW QaO3 QbwC QFl Qan3 QdpR Qbp6 QaEp Qa24 QaRB Qas QY QT QaW Qvv QpJ QZ Qaq QKU QkO QaE Qa4 Qlo Qlr QQ Qa6 QPs QeT Qab QeM Qhk QJ Qag QlY QaMA Qaa QN Qam QqF Qa7 QG Qxl Qqd Qaz Qbv Qad Qae.
Import Qay4 QaDe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem tstore_peers {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
scratchStart<=w2n rec ->(kept_class ev rec addr /\w2n rec<=w2n addr) ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
peers_effect bs pl rows n bo arr tx log builder msg fence first h t /\cellP t ev rec addr(memory h addr).
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
assert(Adr:contained_word tx 72 (tx+n2w 64)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a (_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell;change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\peers_effect bs pl rows n bo arr tx log builder msg fence first h x /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & PairX & Slot & Current).
split;[|split].
2:{ exact(peers_operand bs pl rows n bo arr tx log builder msg fence first h x y
(conj(f_equal snd E)(conj D(conj B (fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory y=memory x))))) PairX). }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM0 & _) & _).
pose proof(peers_frame bs pl rows n bo arr tx log builder msg fence first h h RM0 eq_refl)as Id.
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj Rows(conj Id(conj (fun _ _=>eq_refl) Live))) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj (proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ refine(peers_low bs pl rows n bo arr tx log builder msg fence first h x z PairX D B _ LowW).
intros name I;apply Keys;cbn in I|-*;tauto. }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(packet_stack_writer _ h ev rec addr _ M Fr Gap (proj1 Clear) site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- intros x b ls rt o z At W (vs & A & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(evm_buffer_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ pose proof(evm_buffer_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)
as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(proj1 PairX)as(top & _ & _ & _ & Ptr & _).
refine(peers_trans bs pl rows n bo arr tx log builder msg fence first h x z PairX
(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z top (proj1 PairX) RMz Ptr D B _)).
intros;apply Words;right;lia.
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(high_cell_step x z ev rec addr _ Fr Gap (proj2 Clear) Current
(executing_stack_high_keys x z ev rec Fr Gap ltac:(intros;now rewrite G) High (proj1 Current)) High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(high_cell_step x z ev rec addr _ Fr Gap (proj2 Clear) Current
(executing_stack_high_keys x z ev rec Fr Gap (transient_frame_keys x z args b ls rt o C En Body) High (proj1 Current)) High)as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(QqF.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qhk.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
refine(peers_trans bs pl rows n bo arr tx log builder msg fence first h x z PairX (conj RMz _)).
refine(read_peers_trans x en z bs tx msg (read_peers_frame x en bs tx msg eq_refl) _).
exact(transient_peers start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qhk.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body RMz).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QcB3.

Module QdpS.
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
Import Qaw QFM QY QT QU QyD QZ QaE Qfx QQ QbL Qia QkB Qbh QaH QN Qam Qar QaoJ QaJ Qad Qbe QaS.
Import Qa2 Qac Qa3 Qb2 Qd4.
Import Qay4 QaDe QjA QaD QbE.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Lemma peer_handles {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
peers_effect bs pl rows n bo arr tx log builder msg fence first s t ->
memaddrs t=memaddrs s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R & P) Dom ((_ & (hc & c & _ & Sc & Rc & Wc) &
(ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & O).
pose proof R as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Group & _).
assert(Move:forall base off h r,read_peer bs tx msg base off ->
leaf_table_slot s base off(table_address r) ->truncate_row s h r ->
leaf_table_slot t base off(table_address r) /\truncate_row t hp r).
{ intros base off h r Kind (Addr & Slot) Tr.
destruct(P base off Kind)as(E & Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite <-E in Slot.
pose proof(peer_location t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
split;[split;[now rewrite Dom|exact Slot]|exact(conj(proj1(proj1 Group r I))(proj2 Post))]. }
split.
- split;[exact R|];split;[|split].
+ destruct(Move tx 40 hc c ltac:(unfold read_peer;auto 6) Sc Rc)as(S & T).
exists hp,c;exact(conj H(conj S(conj T Wc))).
+ destruct(Move tx 8 ha a ltac:(unfold read_peer;auto 6) Sa Ra)as(S & T).
exists hp,a;exact(conj H(conj S(conj T Wa))).
+ destruct(Move bs 72 hb b ltac:(unfold read_peer;auto 6) Sb Rb)as(S & T).
exists hp,b;exact(conj H(conj S(conj T Wb))).
- destruct(P msg 152 ltac:(unfold read_peer;auto 6))as(A & _).
destruct(P msg 160 ltac:(unfold read_peer;auto 6))as(B & _).
unfold gas_cell in A,B;unfold Q21.ordered_message_handles,load_table in *;now rewrite A,B.
Qed.
End QdpS.

Module QdpT.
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
Import Qaw QFM QY QT QU QyD QZ QaE Qfx QQ QbL Qia QkB Qbh QaH QN Qam Qar QaoJ QaJ Qad Qbe QaS.
Import Qa2 Qac Qa3 Qb2 Qd4.
Import Qay4 QaDe QjA QaD QbE.
Import Qc5 Qgh Qef.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Lemma peer_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
peers_effect bs pl rows n bo arr tx log builder msg fence first s t ->
(forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i) ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros(R & P) Keep (RM & (hp & A & B & Sa & Sb & Ta & Tb & Sep) & La & Lb).
destruct(P msg 152 ltac:(unfold read_peer;auto 6))as(Ma & Ha).
destruct(P msg 160 ltac:(unfold read_peer;auto 6))as(Mb & Hb).
pose proof(Keep 168 (or_introl eq_refl))as Ea.
pose proof(Keep 176 (or_intror eq_refl))as Eb.
unfold gas_cell in Ma,Mb,Ea,Eb.
split;[exact R|];split.
2:{ unfold child_message_links,load_table in *;rewrite Ea,Eb,Ma,Mb;auto. }
exists hp;split;[unfold load_table;rewrite Ea;exact A|].
split;[unfold load_table;rewrite Eb;exact B|].
split;[exact Sa|split;[exact Sb|]].
pose proof RM as(_ & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & _).
assert(WordAt:forall spec,List.In spec message_access_rows ->
gas_cell s msg(record_offset spec)=Word(load_table(memory s)msg(record_offset spec))).
{ intros spec I;destruct(row_binding_member _ _ _ _ spec W I)as(pre & q & rest & E & ((_ & Slot) & _)).
unfold gas_cell in *;unfold load_table;now rewrite Slot. }
split.
- apply Ha;[rewrite A,La;exact(WordAt (Build_record_table 152 20 24 4) ltac:(now left))|exact Ta].
- split;[|exact Sep].
apply Hb;[rewrite B,Lb;exact(WordAt (Build_record_table 160 52 56 4) ltac:(right;now left))|exact Tb].
Qed.
End QdpT.

Module QdpU.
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
Import QaJv Qcoo QFl QcB3 Qas QY QT Qah QMy QfD Qrb QMB QBz Qazy Qaya Qvv QAu QpJ QaT QZ Qaq QaK Qasv Qtm QaE Q8l Qlo QQ QbO Qab Qai Qct Qaf QcB QJ Qag Qaa Q09 QN QG Qqd QaJ Qgo.
Import Qay4 QaDe.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_dispatch_peers input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(kept_class ev rec addr /\w2n rec<=w2n addr) ->handler_outside ev rec addr ->cellP s ev rec addr(memory s addr) ->
peers_effect bs pl rows n bo arr tx log builder msg fence first s t /\active_child t ev /\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields Rows Fetch Call Clear Hand Cell.
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(sys_journal_globals input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start QcB.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcB.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
rename Key into Kbuf.
refine(simple_peers_cell_dispatch main sys s t ev rec 93 addr bs pl rows n bo arr tx log builder msg fence first
ltac:(cbn;auto 9) Path Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Hit Eq Body Good.
change(reached main sys (function_body guestFn_op_tstore)h)in Hit.
change(evaluate(function_body guestFn_op_tstore,h)=(r,y))in Body.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _)Eq) Cell)).
destruct(tstore_peers start h y bs pl rows n bo arr tx first log (n2w 0) address buf msg fence first lo items ev rec kb r addr
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Kbuf) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Lo Clear Ch H Body Good)
as(Reg & Cy).
split;[|now rewrite Mem in Cy].
exact(peers_trans bs pl rows n bo arr tx log builder msg fence first s h y
(peers_frame bs pl rows n bo arr tx log builder msg fence first s h R Eq) Reg).
Qed.

Theorem tstore_access_peers input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->executing_stack_words s ev rec ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
forall i,i=168 \/i=176 ->
peers_effect bs pl rows n bo arr tx log builder msg fence first s t /\active_child t ev /\gas_cell t ev i=gas_cell s ev i.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call slot Where.
set(x:=(ev+n2w slot)%w).
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+slot)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>slot ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(tstore_dispatch_peers input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items x
D M Base Sys Path Time U P After Fr Gap Lo (proj1 Sx) Fields Rows Fetch Call (conj Cls RxBound) Hd Cell).
Qed.
End QdpU.

Module QcdB.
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
Import QaJv Qcoo QFl QcB3 Qas QY QT Qah QMy QfD Qrb QMB QBz Qazy Qaya Qvv QAu QpJ QaT QZ Qaq QaK Qasv Qtm QaE Q8l Qlo QQ QbO Qab Qai Qct Qaf QcB QJ Qag Qaa Q09 QN QG Qqd QaJ Qgo.
Import Qay4 QaDe.
Import QFo QdpS QdpT QdpU QbMI.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_read_site input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->executing_stack_words s ev rec ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
read_head bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->

read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows
(Ix & child & r & a & b & _ & _ & _ & (St & L)) Fetch Call.
pose proof(proj1 Sx)as(E & R & _).
destruct St as(E' & R' & _);unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(tstore_access_peers input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call)as Access.
pose proof(proj1(Access 168 (or_introl eq_refl)))as Post.
split.
- destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _).
exact(peer_handles s t bs pl rows n bo arr tx log builder msg fence first Post Dom Ix).
- exists ev,rec,a,b;split;[exact Fr|split;[exact Lo|split;[exact Gap|split]]].
+ assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
destruct(tstore_dispatch_rows input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower first (n2w 0) address lo items
D M Base Sys Path Time U P After Fr Gap Lo (proj1 Sx) Floor Rows Fetch Call)as(_ & _ & _ & _ & Live).
exact Live.
+ exact(peer_links s t bs pl rows n bo arr tx log builder msg fence first ev a b Post
(fun i I=>proj2(proj2(Access i I))) L).
Qed.
End QcdB.

Module QbYa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi QEO QaL7 Qr8 Qs3 QsA QbX0 Qb5e QU Qbf QbF QIH Qb1 QbA QjA Qer QPZ QbD.
Import Qaxr QFo QWX QbXZ QaO5 Qas QY QT Qm6 Qav Qap QaT QaK Qak QqL QQ QaR Qa6 QcQ QbO Qab Qai QJ Qaa QN QG Qgo.
Import Qcq Qac.
Import QbAA QcdB QFl QrK QaE.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Definition after_transient:list N:=[84;85;240;241;242;244;245;250;255].
Lemma transient_partition i:List.In i after_self_reads ->i<>93 ->List.In i after_transient.
Proof. unfold after_self_reads,after_transient;cbn[List.In];intros H Ne;assert(93<>i)by congruence;tauto. Qed.

Theorem boundary_reads_transient input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
transaction_fields_after_record x tx /\exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_transient head edge ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_self_reads head edge.
Proof.
intros D start main builder Sys Path U P Time Before After Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec (w2n op) 93)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem (transient_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
pose proof(Qav.declaration_base guestAst _ s0 D)as Base.
destruct(layout_funded_frame start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path Hit Time Funding)
as(_ & _ & root & stack & ev & rec & tail & l & N & X & C & Buf).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Read as(_ & child & r & aa & ak & _ & Low & _ & ((_ & R & _) & _)).
pose proof(proj1(proj1 X))as(_ & Cur & _);rewrite Cur in R;injection R as <-.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Fields & kb & ws & item & items & _ & _ & _ & _ & _ & _ & Rows).
unfold w2w in Fetch;rewrite Code in Fetch.
assert(Fa:transaction_fields_after_record a tx).
{ apply(transaction_field_floor_frame x a tx Fields);intros spec J;unfold gas_cell;now rewrite(f_equal (@memory 64 _) Frame:memory a=memory x). }
pose proof(tstore_read_site input ctxt s0 k sys a b ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Sys (reached_trans _ _ _ _ _ _ Path Hit) ltac:(destruct(evaluate(main,sys))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);cbn in Time;lia)
U P After Fr Gap Low (proj1 X) Fa
(rows_frame_step x a bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Frame Rows)
Read Fetch Run)as(Ix & Warm).
split;intros;assumption.
Qed.
End QbYa.

Module Qcop.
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
Import Qaw QaDR QkF QRH QkM QFM QbgG QJY QbgI QbXA QVW Qabi QaC7 Qa0s QaDP Qan3 Qas QwC Qgh Qc5 QY QT QvB QaW Qqq Qc8 QcS Qsj QuM QsY Qvv Qxc QZ Qaq QkO QzU QgO Qef QQ Qa6 Qg0 QkC Qa9 Qat Qab QhH QaB Qan QJ Qac QbE QkB QaH QN Qam Qar Qa7 Qaz Qbv QzP QaJ Qpt QaX Qgo QaS Qau Qae.
Import Quj.
Import QavW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import QasU QbDr QbnR Qbe8 QbnS QcAY.
Lemma runtime_warm_reads {F}(origin c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order c msg ->pinned_reads origin c bs tx msg ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
pinned_reads origin t bs tx msg.
Proof.
intros M Fr Ev Sk Car Links Order Rx Warm0 Reads Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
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
change(gas_cell e msg 160=Word(table_address b))in Field.
pose proof Layout as(_ & _ & _ & _ & TF & FM & MF & FH & _).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Order)as Gap.
assert(WarmOrder:message_warm_order e msg).
{ apply(message_warm_order_frame c e msg ltac:(lia));[intros ptr Cptr;apply U1;right;unfold contained_word in Cptr;lia|exact Warm0]. }
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
apply(pinned_frame origin u2 _ bs tx msg Final).
refine(resident_set_reads origin e u2 bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b
(block_key_address bs) _ v2 Layout _ Tb2 _ Me T K V Run2 _).
- apply in_or_app;right;rewrite Warm;right;now left.
- apply(older_row_query e hp b _ Tb2).
destruct WarmOrder as(A & B).
unfold load_table in B;unfold gas_cell in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(table_address b))in B.
rewrite Wb0;lia.
- apply(pinned_frame origin z1 e bs tx msg eq_refl).
exact(pinned_peers origin c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1 Rz1
(read_peers_key c1 z1 bs pl rows n bo arr tx log builder msg fence first (proj1 Order) (proj2 Order) G1 D1 B1 U1 Rc1)
D1 (pinned_frame origin c c1 bs tx msg eq_refl Reads)).
Qed.

Lemma storage_warm_reads {F}(origin c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order c msg ->pinned_reads origin c bs tx msg ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
pinned_reads origin t bs tx msg.
Proof.
intros M Fr Ev Sk Car Links Order Prefix.
refine(runtime_warm_reads origin c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v M Fr Ev Sk Car Links Order _).
destruct Prefix as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay.
Qed.
End Qcop.

Module QdpV.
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
Import Qaw QaDR QkF QRH QkM QFM QbgG QJY QbgI QbXA QVW Qabi QaC7 Qa0s QaDP Qan3 Qas QwC Qgh Qc5 QY QT QvB QaW Qqq Qc8 QcS Qsj QuM QsY Qvv Qxc QZ Qaq QkO QzU QgO Qef QQ Qa6 Qg0 QkC Qa9 Qat Qab QhH QaB Qan QJ Qac QbE QkB QaH QN Qam Qar Qa7 Qaz Qbv QzP QaJ Qpt QaX Qgo QaS Qau Qae.
Import Quj.
Import QavW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import QasU Qcop QbDr QaDe Qbe8 QbnR.
Section Prelude.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64) (a b:table_instance).
Variables ws:word 64.
Variable cache:table_instance.
Hypothesis M:mapped h.
Hypothesis Links:linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b.
Hypothesis Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:frame_record ev.
Hypothesis Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb).
Hypothesis K88:88<=w2n kb.
Hypothesis Kpl:w2n kb+128<=w2n pl.
Hypothesis Sk:FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)).
Hypothesis Order:storage_key_order bs tx.
Hypothesis PL:w2n pl+64<=w2n bs.

Local Abbreviation Cx:=(fun x:state 64 F=>cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Lemma sload_before_reads (origin x y:state 64 F)site f args body ls rt v:
lreach (function_body guestFn_op_sload) h site x ->calls_here site f args ->before_storage_calls f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Cx x ->message_warm_order x msg ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first ->
pinned_reads origin x bs tx msg ->pinned_reads origin y bs tx msg.
Proof.
intros At Here Allow En Run Ex Sx Cache Warm Ry Reads.
assert(KB:w2n kb+128<=w2n bs)by lia.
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
exact(storage_warm_reads origin c y bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb
Mx Fr Ex Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L Order
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Warm
(pinned_frame origin x c bs tx msg eq_refl Reads) Run). }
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
destruct(iwsk_frame c y v(block_key_address bs)C Sx ltac:(destruct Order;pose proof(w2n_lt tx);lia) Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En Qvv.charge_lookup)as ->.
destruct(charge_gas_frame c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with (w2n heap_limit) in Start.
intros u H;apply W;intros ->;rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W).
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_ & _ & _ & top & o & f' & w & Lay & _);exists top,o,f',w;exact Lay. }
pose proof Rx as(hp & _ & _ & _ & H & _ & Lim & _).
refine(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first Rx Ry _ D Reads).
destruct W as[W|[W|W]].
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rx Ry H D B _));intros;apply W;lia.
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rx Ry H D B _));intros;apply W;right;lia.
- exact(read_peers_key x y bs pl rows n bo arr tx log builder msg fence first (proj1 Order)(proj2 Order) Gl D B W Rx).
Qed.
End Prelude.
End QdpV.

Module QbNc.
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
Import Qdu Qbqb Qgh Qc5 QY QT QvB QU Qqq QcS Qsj QsY Qxc Qaq QzU QQ Qa6 Qg0 Qat QaB QaOa QhL Qg2 Qac QbE QaH QN Qar Qaz Qbv QzP QaJ Qbe QaS Qau.
Import Qay4 QaSI QbnR QasU Qbe8.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

 
Lemma transaction_storage_peers {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->has_word s(strlit "k")key ->
evaluate(mark_read_call 24 "k",s)=(None,t) ->read_peers s t bs tx msg.
Proof.
intros G M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) "k" tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).

assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).

refine(read_peers_trans s en t bs tx msg (read_peers_frame s en bs tx msg Entry) _).
refine(read_peers_trans en fin t bs tx msg _ (read_peers_frame fin t bs tx msg Exit)).
refine(nonread_mutation_peers en fin bs pl rows n bo arr tx log builder msg fence first row (table_address item) rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G) Member ltac:(discriminate) ltac:(discriminate)
SlotE Me T _).
left;exists key,(n2w 1);exact(conj K(conj V Body)).
Qed.
End QbNc.

Module QcVm.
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
Import Qp5 QasU QaFw QbsM Qa3 Qas QT Qav QbHK QaH0 QHw Qap QpJ Qak QaE QQ Qcc Qab Qai QSt QJ QhL Qcf Qaa QN Qam QG QaLc Qafd QaJ Qad.
Import QY QZ QavW.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem storage_witness_reads origin input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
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
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time (Idx & Pins).
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(J:24<=journal_bytes)by(vm_compute;discriminate).
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(W:forall b len a,X b len ->contained_word b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(Keep:forall a,storage_live_cell s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a).
{ intros a I.
assert(Fp:wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r & b & len & Rw & Sg & C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(rollback_footprint_above_block s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia) Fp)as B.
destruct I as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]].
+ apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+ apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W log journal_bytes a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+ destruct(live_row_bounds s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data) Sg)as(Lb & Sz & Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
}
pose proof RM as(h & os & fs & ws & Lay).
pose proof(proj1 Lay)as H';pose proof(eq_trans(eq_sym H)H')as Eq;injection Eq as <-.
assert(Frame:forall a,undo_read_cell s bs tx msg os fs ws a ->memory t a=memory s a).
{ intros a I;apply Keep;destruct I as[C|[C|[C|(r & b & len & Ir & _ & Sg & C)]]];[now left|right;now left|right;right;now left|].
do 4 right;exists r,b,len;split;[|auto];exists hp,os,fs,ws;split;[exact Lay|split;[exact Ext|apply List.in_or_app;now right]]. }

split.
- exact(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws Lay P (proj1 Span) D Byte Idx Frame).
- intros off I;rewrite <-(Pins off I);unfold gas_cell;apply Frame;right;right;left.
unfold contained_word;destruct I as[->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcVm.

Module QcVn.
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
Import QaDR QRH QkM QFM QaFy Qjw QhU Qapw QatU Qvb Qp5 Qabi Qbta QaQT Qbtb Qa9T Qa8n Qa8m QbAh QmL Q9s QayE QaNr QaSD QFl Q1e QaQL QbRK QaDQ Qa8f QakA Qa64 QbXu QLQ QaKD QjU Qali Qas QY QT QvB QU Qba QcS Qsj QsY Qap QpJ Qaq QkO QaE QjK Qef QQ Qa6 Qab Qai QSt QfH Qan QJ Qc9 QaOa QhL Qac Qaa QN Qa7 QG Qaz QaOg Qbv QzP Qgo QdJ Qau Qae.
Import QasU QbDr Qbe8 QbnR QbNc QbbG QcVm.
Import QavW.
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

Theorem readable_storage_read_handles {F}(origin head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->pinned_reads origin c bs tx msg ->
(forall before last,reached read_storage_body c after_storage_mark before ->has_word before(strlit "addr")addr ->
cache_prefix before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->pinned_reads origin before bs tx msg ->pinned_reads origin last bs tx msg) ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->pinned_reads origin t bs tx msg.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Idx Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Prefix:exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\(G mid /\R mid) /\pinned_reads origin mid bs tx msg).
{ pose proof(proj1 M)as C;pose proof(proj1 Order)as BL.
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
- destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
- split.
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
+ pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
+ assert(Post:G mid /\R mid).
{ refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _ (bind_same _ _ _) Mark).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
split;[exact Post|].
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x1 Gx)as Rx.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mid (proj1 Post))as Ry.
refine(pinned_peers origin x1 mid bs pl rows n bo arr tx log builder msg fence first Rx Ry
(transaction_storage_peers x1 mid bs pl rows n bo arr tx log builder msg fence first (block_key_address bs)
Rx Mx (bind_same _ _ _) Mark) (proj1(evaluate_invariants _ _ _ _ Mark)) _).
apply(pinned_frame origin z1 x1 bs tx msg eq_refl).
exact(pinned_peers origin c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1
(rt_same x1 z1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)
(read_peers_key c1 z1 bs pl rows n bo arr tx log builder msg fence first BL (proj2 Order) G1 D1 B1 U1 Rc1)
D1 (pinned_frame origin c c1 bs tx msg eq_refl Idx)).
}
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct Prefix as(mid & last & L & End & Close & A & Km & Cm & (Gm & Rm) & Im).
apply(pinned_frame origin last t bs tx msg Close).
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ M Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(pinned_frame origin mid last bs tx msg Frame Im).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(pinned_frame origin done_ last bs tx msg Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:pinned_reads origin marked bs tx msg).
{ exact(block_mark_reads origin mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head marked (proj1 W))
(readable_block_frame mid mark bs addr Entry Km) Mk K Write (pinned_frame origin mid mark bs tx msg Entry Im)). }
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(cache_frame_eq mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(readable_block_frame mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
apply(Witness before done_ AtWitness Ab (cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gb Rb Read);[|exact(pinned_frame origin marked before bs tx msg Next Ik)].
assert(Bound:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.

Theorem readable_beacon_get_storage_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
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
G c ->R c ->pinned_reads origin c bs tx msg ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(readable_storage_read_handles origin head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root) Addr Sk KeyOrd PL Gap After O BA Low Cache Key Idx _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut Ib.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(storage_witness_reads origin input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End Ib).
- destruct KeyOrd;lia.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QcVn.

Module QdpW.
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
Import Qht QdZ Qbl QaGB QaRD QRH QkM QaFy Qapw QJb QQg QVW QaO3 Qp5 Qzm Qabi QbMR QbAh Qc1 QmL QaAh Qa0s QaIM QaFS QbXK Qbp7 QFl Q1e Qan3 Qa24 QaTM QaTK QaSA QaTJ QjU Qas QY QT Qah QaW QU QMy QiD Qh3 QMB Qazy Qaya Qap QpJ QaT Qaq Qtm QaE Q8l Qa4 Qef QQ QcP Qa6 QPs QeT Qxu Qab Qai QeM Qct Qaf QcB Qan QJ QaY Qc9 Qag QaMA Qaa Q09 Qqy QN Qa7 QeH QG Qxl Qaz Qbv Qad QdJ Qae.
Import QavW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import QasU QbDr QcVn.
Theorem readable_sload_get_reads origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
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
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
G h ->R h ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->pinned_reads origin x bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep Gh Rh At Here En Run Time Reads.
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
exact(readable_beacon_get_storage_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(pinned_frame origin x c bs tx msg eq_refl Reads) Run Time).
Qed.
End QdpW.

Module QdpX.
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
Import Qht QdZ Qbl QaGB QaRD QRH QkM QaFy Qapw QJb QQg QVW QaO3 Qp5 Qzm Qabi QbMR QbAh Qc1 QmL QaAh Qa0s QaIM QaFS QbXK Qbp7 QFl Q1e Qan3 Qa24 QaTM QaTK QaSA QaTJ QjU Qas QY QT Qah QaW QU QMy QiD Qh3 QMB Qazy Qaya Qap QpJ QaT Qaq Qtm QaE Q8l Qa4 Qef QQ QcP Qa6 QPs QeT Qxu Qab Qai QeM Qct Qaf QcB Qan QJ QaY Qc9 Qag QaMA Qaa Q09 Qqy QN Qa7 QeH QG Qxl Qaz Qbv Qad QdJ Qae.
Import QavW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import QkC QbMS Qgo QasU QaDe QbnR QatU QdpV QdpW Qbe3.
Theorem readable_sload_reads_exit origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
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
message_warm_order h msg ->transaction_fields_after_record h tx ->
pinned_reads origin h bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time Warm Fields Reads.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia) All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y:state 64 HostMemory=>pinned_reads origin y bs tx msg).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte (Hx & Gx & Rx).
assert(Op:operand_heap x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
split;[|exact(conj Gy (operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx))].
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head y Gy)as B.
pose proof A as(top & _ & _ & _ & H & _).
refine(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first A B
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y top A B H Dom Byte _)) Dom Hx).
intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Post:Q t).
2:{ exact(proj1 Post). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move sload_allowed _ M sload_checked r t
(conj Reads (conj Gh Rh)) Run _).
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
assert(Gz:G z).
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)as B.
pose proof A as(hp & _ & _ & _ & H & _ & Lim & _).
refine(pinned_peers origin x z bs pl rows n bo arr tx log builder msg fence first A B
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z hp A B H Dom Byte _)) Dom LiveX).
intros loc L E;apply LowW;exact(N.le_trans _ _ _ E Lim). }
split;[exact Gz|].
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
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)as B.
pose proof A as(top & _ & _ & _ & H & _).
refine(pinned_peers origin x z bs pl rows n bo arr tx log builder msg fence first A B
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z top A B H Dom Byte _)) Dom LiveX).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(readable_sload_get_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia))as(Keep & Rest).
split;[|exact Rest].
exact(readable_sload_get_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Slot Ptr Cell Key Cache Sep Gh Rh Visit Here En Body ltac:(lia) LiveX).
+ assert(Allowed:before_storage_calls f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(readable_sload_prelude_call head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct(readable_sload_early_records h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl (All _ _ (reached_root _ _)) Order PL x site f args
(fun q u L=>All q u(lreach_reached _ _ _ _ L)) Cache Warm Fields Visit Here (or_introl Allowed))as(_ & Wx & _ & Cx & _).
exact(sload_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl (All _ _ (reached_root _ _)) Order PL origin x z site f args body ls rt v
Visit Here Allowed En Body (proj1 Current) (All _ _ At) Cx Wx
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz) LiveX).
Qed.
End QdpX.

Module QcVo.
Import QaKC Q9s QjK.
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
Import Qht QdZ Qbl QaGB QaRD QRH QkM QaFy Qapw QJb QQg QVW QaO3 Qp5 Qzm Qabi QbMR QbAh Qc1 QmL QaAh Qa0s QaIM QaFS QbXK Qbp7 QFl Q1e Qan3 Qa24 QaTM QaTK QaSA QaTJ QjU Qas QY QT Qah QaW QU QMy QiD Qh3 QMB Qazy Qaya Qap QpJ QaT Qaq Qtm QaE Q8l Qa4 Qef QQ QcP Qa6 QPs QeT Qxu Qab Qai QeM Qct Qaf QcB Qan QJ QaY Qc9 Qag QaMA Qaa Q09 Qqy QN Qa7 QeH QG Qxl Qaz Qbv Qad QdJ Qae.
Import QavW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import QasU QbDr QaDe QbnR QdpX QkC Qgo QbMS.
Theorem sload_dispatch_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:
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
message_warm_order s msg ->transaction_fields_after_record s tx ->beacon_reads s bs tx msg ->pinned_reads s t bs tx msg.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Rows Gs Fetch Run Warm Fields Reads.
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
set(Post:=pinned_reads s t bs tx msg).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & Qt & St);exact(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl)). }
refine(placed_rows_dispatch Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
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
destruct(readable_sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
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
destruct(readable_sload_reservations_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End)
as(Reserve & Ry & Bank).
assert(Wh:message_warm_order h msg).
{ apply(message_warm_order_frame s h msg ltac:(pose proof(w2n_lt hp);lia));[|exact Warm].
intros;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory s). }
assert(Fh:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame s h tx Fields);intros;unfold gas_cell;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory s). }
pose proof(readable_sload_reads_exit s input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End Wh Fh (pinned_frame s s h bs tx msg Eq (conj Reads(fun _ _=>eq_refl))))as ReadY.
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
pose proof Ry as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof(peers_low bs pl rows n bo arr tx log builder msg fence first y y t
(peers_frame bs pl rows n bo arr tx log builder msg fence first y y RM eq_refl) Dm Byte
ltac:(intros name I;apply Keys;cbn in I;cbn;tauto) Words)as(Rt & Peers).
exact(pinned_peers s y t bs pl rows n bo arr tx log builder msg fence first RM Rt Peers Dm ReadY).
Qed.
End QcVo.

Module QcVp.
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
Import QFM QQg Q9L QMv QbAb QbnH Qb4f QrK QLQ Qas QY QT QMy QfD Qh3 Qap QaT QZ Qaq QaK Qi5 Qlo Qef QQ QkC Qai QJ QN QG Qqd Qgo QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem sload_access_cells input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R K Layout Fetch Call i I.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
unfold gas_cell;set(x:=(ev+n2w i)%w).
pose proof(proj1 Live)as Sx.
pose proof(executing_stack_floor s ev rec Sx)as Lo.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->j<>i ->x<>(ev+n2w j)%w)
by(intros j J Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros j J;apply Ne;cbn in J;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros j J;apply Ne;cbn in J;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Cls RxBound Hd Cell).
Qed.
End QcVp.

Module QcB4.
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
Import Qaw QFM QbgE QbDO Qbz9 Qa26 Qa4k QaH1 QcC QY QU QDu QFq QyD QpJ QZ QaE QaQH QQ QbL QauP QaH QN Qam Qar QxA QaoJ QaJ Qad Qbe Qxt QaS Qd4 Qae.
Import Qay4 Qjw Qbs5 Qb2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem selected_read_peers {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
read_peers s t bs tx msg.
Proof.
intros M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _ & _ & Block & Tx & Warm & G & ND & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Finish:forall stop,heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) ->
(forall q b len a,List.In q active ->table_address q<>table_address outer ->
instance_segments q b len ->contained_word b len a ->memory t a=memory s a) ->
read_peers s t bs tx msg).
{ intros stop Pt Align Grow Keep Peer.
unfold active in *.
rename G into Group.
set(sp:=Build_record_table 32 20 24 8).
assert(Sp:List.In sp tx_rows)by(unfold sp;cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ sp Tx Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
assert(Id0:table_address outer=table_address item).
{ pose proof(proj2 Slot)as So;pose proof(proj2 Sl)as Sq;change(gas_cell s tx 32=Word(table_address item))in Sq;congruence. }
intros base off P;split.
- unfold gas_cell;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
+ apply(Keep bs 80);[left;left;left;auto|left;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep tx 72);[left;right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep tx 72);[left;right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h r ReadSlot Tr;apply(truncate_row_segments s t h r Tr D B).
pose proof(peer_location s bs tx msg old fresh warm base off h r hp _ Block Tx Warm Group P ReadSlot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
assert(Distinct:table_address item<>table_address r).
{ destruct Loc as[Old|[(Fresh & spec & Member & E & ->)|Hot]].
- rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist.
rewrite Eq0,app_assoc,map_app in Dist;cbn[map]in Dist.
intro Same;apply(List.NoDup_remove_2 (map table_address(old++pre0))(map table_address rest0)(table_address item) Dist).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(Diff:record_offset sp<>record_offset spec).
{ change(record_offset sp)with 32;destruct P as[(Q & _)|[(_ & [A|A])|(Q & _)]];try rewrite Q in *;lia. }
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist;rewrite map_app in Dist.
apply(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))sp spec _ _ Sp Member Diff Sl).
split;[exact(proj1(proj1 Binding))|now rewrite E].
- assert(Cut:(old++fresh)++warm=(old++pre0)++item::(rest0++warm))by(rewrite Eq0;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2 (map table_address(old++pre0))(map table_address(rest0++warm))(table_address item) ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto. }
intros b len a Seg Cell;refine(Peer r b len a I _ Seg Cell);rewrite Id0;exact(not_eq_sym Distinct). }
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
assert(Width:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell s tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique s hp hp outer q (proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
destruct Query as[Created|[Early|[High End]]].
+ destruct(miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro (created_outer_query s bs tx msg fence first hp outer target Created (proj2 Slot) H Ro)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia) Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply remove_spec;auto.
+ destruct(miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro (storage_early_query s tx hp log kb outer registry target Live Early)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia) Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply remove_spec;auto.
+ destruct(scratch_miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro High ltac:(lia) Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia) Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply remove_spec;auto.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=remove_address r items).
assert(Group:reusable_instance_group s hp owns(r::(rest++active))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(remove_spec _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->table_address r<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns (rest++active) M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & Aln & Grow & Id & _ & _ & Gt & Keep & Peer).
apply(Finish stop Pt Aln Grow Keep);intros q b len a I0 _;apply Peer;apply List.in_or_app;auto.
Qed.
End QcB4.

Module QcB5.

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
Import Qb30 QcmO QcmP QcmQ Q1e Qad.
Import QRH QkM QhU QbMC QczJ Qvb Qp5 QmL QaH1 QFl QaMF Qas QT QU Qap QpJ QaE QQ QcP Qtl Qp3 QTk Qab Qai QJ Qc9 Qac Qaa QN QG QxA QdJ.
Import Qc1 Qcnt QatU QcAO Qar Qam.
Import QaQ QbIo Qa9W QavW QcB4 QccO Qapw Qq1 QhL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem sstore_read_selection origin input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx target ->account_block_key s bs target ->pinned_reads origin s bs tx msg ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\pinned_reads origin en bs tx msg /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Pins Addr Key Run Time.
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
assert(Save:pinned_reads origin after bs tx msg).
{ exact(located_optional_reads origin input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ (Qaa.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target (account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))
(pinned_frame origin s account bs tx msg Entry Pins)). }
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
split;[exact(pinned_frame origin after x bs tx msg E Save)|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem located_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->separated_block_account_key bs target ->pinned_reads origin y bs tx msg ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\pinned_reads origin z bs tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Above Body Bound.
assert(Keys:account_key_phase true y tx target /\account_block_key y bs target).
{ destruct Position as[Early|Hi].
- exact(located_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(sstore_read_selection origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Marks Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Rec & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(located_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
pose proof(selected_read_peers en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia) After Older A K T ltac:(right;destruct Position;[left;lia|now right]) Update)as Peers.
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exact(pinned_frame origin fin z bs tx msg Frame
(pinned_peers origin en fin bs pl rows n bo arr tx log builder msg fence first (RM en Ge) (RM fin Gf) Peers
(proj1(evaluate_invariants _ _ _ _ Update)) Rec)).
Qed.
End QcB5.

Module QdpY.
Import SourceSemantics.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QRH QkM Qapw QatU Qa5H Qp5 Qabi Qbta Qa9T Qa8n Qa8m QmL QaSD QFl Q1e QbXu QjU Qali Qas QY QT QU Qap QpJ Qaq Qgn QaE QjK Qef QQ Qa6 Qab Qai QSt QfH Qan QJ Qc9 QhL Qac Qpa Qaa QaH QN Qa7 QG Qaz QaOg Qbv QdJ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import QavW QbbG QcVm.
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem readable_beacon_original_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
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
G c ->R c ->pinned_reads origin c bs tx msg ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 KeyOrd);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(pinned_frame origin c t bs tx msg Frame Idx).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(pinned_frame origin done_ t bs tx msg Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:pinned_reads origin marked bs tx msg).
{ exact(block_mark_reads origin mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head marked (proj1 W))
(readable_block_frame c mark bs addr Entry Key) Mk K Write (pinned_frame origin c mark bs tx msg Entry Idx)). }
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock done_)by lia.
refine(storage_witness_reads origin input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End (pinned_frame origin marked before bs tx msg Next Ik)).
apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QdpY.

Module QcB6.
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
Import QaDR QRH QkM QFM QaFy Qjw QhU Qapw QatU Qvb Qp5 Qabi Qbta QaQT Qbtb Qa9T Qa8n Qa8m QbAh QmL Q9s QayE QaNr QaSD QFl Q1e QaQL QbRK QaDQ Qa8f QakA Qa64 QbXu QLQ QaKD QjU Qali Qas QY QT QvB QU Qba QcS Qsj QsY Qap QpJ Qaq QkO QaE QjK Qef QQ Qa6 Qab Qai QSt QfH Qan QJ Qc9 QaOa QhL Qac Qaa QN Qa7 QG Qaz QaOg Qbv QzP Qgo QdJ Qau Qae.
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

Import QavW QdpY QcVn.
Theorem store_original_reads origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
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
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(pinned_reads origin x bs tx msg ->pinned_reads origin t bs tx msg).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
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
- intros Ix.
exact(readable_beacon_original_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(pinned_frame origin x c bs tx msg eq_refl Ix) Run Time).
Qed.
Theorem store_current_reads origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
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
pinned_reads origin x bs tx msg ->(G t /\R t) /\pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix.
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
exact(readable_beacon_get_storage_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
(pinned_frame origin x c bs tx msg eq_refl Ix) Run Time). }
Qed.
End QcB6.

Module QdpZ.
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
Import Qbbx QRH QkM QFM Qb4C Qjw QbwH QbwI QhU Qapw QQg QatU Qvb Qp5 Qabi QaQT Qbtb Qa9T Qc1 QmL Qa4q QbD8 QbR3 Q9s QayE QaNr QaOk QaDS QaO6 QaUN QaJ4 QFl Q1e QrK Qbs9 QLQ QjU Qas QY QT Qah Qqq QMy Qh3 Qcm QMB QsY Qazy Qaya Qap QpJ QaT Qaq QaK Qtm QkO QaE Qi5 Q8l Qa4 QH6 Qef QQ Qa6 Qab Qai Qaf QcB QJ QaY Qc9 QhL Qac Qag Qaa Q09 QN Qa7 QG Qaz Qbv QdJ Qae.
Import Qan Qa8e QaFy QavW QaDe Qbe8 QcB6 Qcop QbIB QcAQ QbMM Qq1 QVW QaH.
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

Theorem store_body_reads origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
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

G h ->R h items ->
let Live:=fun u=>G u /\pinned_reads origin u bs tx msg /\pending_reservations h u bs pl rows n bo arr tx log builder msg fence first in
pinned_reads origin h bs tx msg ->
(forall site args x p ls rt v z,lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->G t /\pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
assert(Done:Live t);[|exact(conj(proj1 Done)(proj1(proj2 Done)))].
refine(sstore_flow h t ev Live r lower M Ev Fr _ _ (conj Gh(conj Ih(fun _ _ RX=>RX))) Run Good Time).
- intros x y Mx Op (Gx & Ix & Pre).
pose proof(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
refine(conj Gy(conj _ (pending_operand h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia) Order Op Pre))).
destruct Op as(_ & Dm & B & W).
pose proof(RM x Gx)as(hp & _ & _ & _ & H & _ & Lim & _).
refine(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first (RM x Gx)(RM y Gy)
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp (RM x Gx)(RM y Gy) H Dm B _)) Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here (Gx & Ix & Pre) En Body Bound.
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
intros _ X RX;specialize(Pre (RM x Gx) X RX).
exact(storage_warm_reservations head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body X (preserve_reservations_frame x e bs tx msg fence first eq_refl X Pre)).
+ destruct(readable_saved_original_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx & Step).
destruct(store_original_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz & _) & Keep). refine(conj Gz(conj (Keep Ix) _)).
intros _;exact(preserve_reservations_trans h x z bs tx msg fence first (Pre Rx) Step).
+ pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:readable_block x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(created_key_reads x bs tx msg fence first target (created_key_keep h x bs tx msg fence first target (Pre (RM x Gx)) Created) Index))
as(hq & item & Pq & Sq & Rq & Wq & Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(located_readable_key x bs pl rows n bo arr tx log builder msg fence first target (RM x Gx) Index Pos). }
destruct(store_current_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz & _) & Iz).
refine(conj Gz(conj Iz _)).
intros _;refine(preserve_reservations_trans h x z bs tx msg fence first (Pre (RM x Gx)) _).
destruct Position as[Created|Pos].
* exact(proj2(created_current_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Created Pre Gh Rh At Here En Body Bound Index)).
* exact(proj2(saved_current_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2(proj1(proj2(proj1 Ih)))) Pos) Cache Sep PW Placed Loc Pos Gh Rh At Here En Body Bound Index)).
+ exact(Write site args x p ls rt v z At Here (conj Gx(conj Ix Pre)) En Body Bound).
Qed.
End QdpZ.

Module QcB7.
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
Import Qaw QFM Qjw QbwH Qbs5 QbgE QbDO QatU Qp5 Qc1 Qb4l QRz QmL Qa26 QaH1 QFl QLQ QaMF Qas QcC QY QT QU QDu QFq QyD Qap QpJ QZ Qcv QaE QaQH QQ QcP Qab Qai QJ QhL Qac QbL Qaa QauP QaH QN Qam Qar QG QxA QaoJ QaJ Qad Qbe Qxt QaS Qd4 QdJ Qae.
Import QcB4 QbbH QavW QcnT.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem created_read_selection origin input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
created_key s bs tx msg fence first target ->read_indexes s bs tx ->pinned_reads origin s bs tx msg ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\(preserves_reservations s en bs tx msg fence first /\pinned_reads origin en bs tx msg) /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Marks Addr Key Run Time.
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
assert(Save:preserves_reservations s after bs tx msg fence first).
{ apply(preserve_reservations_trans s account after bs tx msg fence first (preserve_reservations_frame s account bs tx msg fence first Entry)).
exact(resident_reservations input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ (Qaa.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target Phase
Block Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))). }
assert(Rec:pinned_reads origin after bs tx msg).
{ exact(resident_optional_reads origin input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ (Qaa.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target Phase Block Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))
(pinned_frame origin s account bs tx msg Entry Marks)). }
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
split;[refine(conj _ (pinned_frame origin after x bs tx msg E Rec));exact(preserve_reservations_trans s after x bs tx msg fence first Save (preserve_reservations_frame after x bs tx msg fence first E))|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem created_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->created_key y bs tx msg fence first target ->pinned_reads origin y bs tx msg ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\pinned_reads origin z bs tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Above Body Bound.
destruct(created_read_selection origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Position Iy Marks Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & (Save & Rec) & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(created_key_row en bs tx msg fence first target (Build_record_table 32 20 24 8) hp outer
(created_key_keep y en bs tx msg fence first target Save Position) ltac:(cbn[tx_rows List.In];tauto) eq_refl
(proj2 Slot) Ptr (proj1 Ro))as Query.
pose proof(resident_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Query A K T Update)as Gf.
pose proof(selected_read_peers en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia) After Older A K T (or_introl(created_key_keep y en bs tx msg fence first target Save Position)) Update)as Peers.
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exact(pinned_frame origin fin z bs tx msg Frame
(pinned_peers origin en fin bs pl rows n bo arr tx log builder msg fence first (RM en Ge) (RM fin Gf) Peers
(proj1(evaluate_invariants _ _ _ _ Update)) Rec)).
Qed.
End QcB7.

Module Qdp0.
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
Import Qbbx QRH QkM QFM Qb4C Qjw QbwH QbwI QhU Qapw QQg QatU Qvb Qp5 Qabi QaQT Qbtb Qa9T Qc1 QmL Qa4q QbD8 QbR3 Q9s QayE QaNr QaOk QaDS QaO6 QaUN QaJ4 QFl Q1e QrK Qbs9 QLQ QjU Qas QY QT Qah Qqq QMy Qh3 Qcm QMB QsY Qazy Qaya Qap QpJ QaT Qaq QaK Qtm QkO QaE Qi5 Q8l Qa4 QH6 Qef QQ Qa6 Qab Qai Qaf QcB QJ QaY Qc9 QhL Qac Qag Qaa Q09 QN Qa7 QG Qaz Qbv QdJ Qae.
Import QaH QcB5 QcnG QbIB Qq1 QdpZ QavW QcB7.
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

Theorem sstore_body_pinned origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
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
G h ->R h items ->
pinned_reads origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->G t /\pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(store_body_reads origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here (Gx & Pins & Pre) En Body Bound.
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
refine(conj Gz(conj Iz _)).
intro Rt;refine(preserve_reservations_trans h x z bs tx msg fence first (Pre (RM x Gx)) _).
exact(preserve_reservations_trans x y z bs tx msg fence first (preserve_reservations_frame x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End Qdp0.

Module Qdp1.
Import QjK Qcc QcJ.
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
Import Qbbx QRH QkM QFM Qb4C Qjw QbwH QbwI QhU Qapw QQg Qvb Qp5 Qabi QaQT Qbtb Qa9T Qc1 QmL Qa4q QbD8 QbR3 Q9s QayE QaNr QaOk QaDS QaO6 QaUN QaJ4 QFl Q1e QrK Qbs9 QLQ QjU Qas QY QT Qah Qqq QMy Qh3 Qcm QMB QsY Qazy Qaya Qap QpJ QaT Qaq QaK Qtm QkO QaE Qi5 Q8l Qa4 QH6 Qef QQ Qa6 Qab Qai Qaf QcB QJ QaY Qc9 QhL Qac Qag Qaa Q09 QN Qa7 QG Qaz Qbv QdJ Qae.
Import QasU QiY Qdp0 QcUR QavW QatU.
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

Theorem sstore_dispatch_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first s ev ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n tx+72<=w2n address ->remaining_links s tx ->w2n msg+176<=lo ->beacon_reads s bs tx msg ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
pinned_reads s t bs tx msg /\active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Layout Fetch Run.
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
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
pose proof Loc as(pm0 & addr0 & P0 & C0 & K0 & L0).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))
as(cm & target & Ptr & Cell & Safe & Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(simple2_reads_dispatch 85 (or_introl eq_refl) main sys s t ev rec bs pl rows n bo arr tx log builder msg fence first (proj1(proj1 Live)) Path Fetch Ms Fr Gap
(executing_stack_floor s ev rec(proj1 Live)) _ Run).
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
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:remaining_links h tx)by(exact(proj2(call_records_frame s h tx msg Eq)Marks)).
assert(Mode:created_key h bs tx msg fence first target \/Qq1.separated_block_account_key bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(created_key_keep s h bs tx msg fence first target (preserve_reservations_frame s h bs tx msg fence first Eq) Created). }
pose proof(sstore_body_pinned s input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF
(fun p u A=>Sk p u(lreach_reached _ _ _ _ A)) Safe Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep Mode PW (cache_placed_eq s h ws bs Eq Placed) Location Hm
HereG
(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia) After Eq Rows)
(pinned_frame s s h bs tx msg Eq (conj Reads(fun _ _=>eq_refl))) Older Above Eval Good End)as(Gy & Pins).
exact(conj(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h y Gy)Pins).
Qed.
End Qdp1.

Module QcVq.
Import QjK.
Import Qcc QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QEO Qaxr Qs3 Qp5 Qzm QbzW Qas QT Qap Qre QaT QaK QaE Qp9 QQ QaR Qai Qer QJ Qaa QN QG Qaz QdJ.
Import QbRI QrK QoW Qi5 QGn Q09 QMy QkH.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.



Import Q9t QFo QbM8 Qabi QWX QcVo QcVp QbR9 QatU Qc5 QY QbE.
Import QQg Qct Qdp1 Qb4I Qb4J QbMT QbAa QaG6 QiY QZ Qaq.
Theorem sstore_head_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding Joint
Sponge Nib PL B After O BA Low Older Above Packet KeyGap Early Fetch Call Before Key Kpl Target
Layout.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path)as OriginHead.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & _ & _ & Al & _).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & Slot & Account).
pose proof(proj1(proj2 Before))as(Warm & Fields).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint)as Reads.
pose proof(proj1(proj2 Target))as Marks.
assert(Align:aligned_stack s ev rec)by exact(conj(proj1 X)(ex_intro _ _ (conj H32 Al))).
destruct(sstore_dispatch_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L (proj1 Ix) (proj1 Target ev E) Before KeyGap After O BA Low Older Marks Above Reads Key Layout Fetch Call)
as((Post & Pins) & _).
destruct(proj1 Target ev E)as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Safe:forall i,i=168 \/i=176 ->sstore_word ev (ev+n2w i)%w).
{ intros i I j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Off in Eq by lia;lia. }
assert(PlacedPost:G t /\startup_stack t ev rec).
{ destruct Position as[Pos|Pos].
- destruct(located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib OriginHead (ex_intro _ driver Path) Early PL KeyGap After O BA Low
Older Above Packet Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call (Safe _ (or_introl eq_refl))
ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
- destruct(created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib (ex_intro _ driver Path) Early PL KeyGap After O BA Low
Older Above Packet Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call (Safe _ (or_introl eq_refl))
ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
}
destruct PlacedPost as(Gt & Stack).
refine(reads_to_head t ev rec bs pl rows n bo arr tx log builder msg fence first
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt))) Post Fr Lo Gap Stack _).
assert(Cells:forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell.
assert(Diff:(ev+n2w i)%w<>(rec+n2w 32)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Off,R32 in Eq by lia;lia).
destruct Position as[Pos|Pos].
- refine(proj2(located_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache (ev+n2w i)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call
(Safe i I) ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia) (conj _ Diff))).
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia.
- refine(proj2(created_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache (ev+n2w i)%w D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call
(Safe i I) ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia) (conj _ Diff))).
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia.
}
unfold child_message_links,load_table;unfold gas_cell in Pins,Cells.
rewrite (Cells 168 (or_introl eq_refl)),(Cells 176 (or_intror eq_refl)),
(Pins 152 (or_introl eq_refl)),(Pins 160 (or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End QcVq.

Module QcVr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QEO Qaxr Qs3 Qp5 Qzm QbzW Qas QT Qap Qre QaT QaK QaE Qp9 QQ QaR Qai Qer QJ Qaa QN QG Qaz QdJ.
Import QbRI QrK QoW Qi5 QGn Q09 QMy QkH.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.



Import Q9t QFo QbM8 Qabi QWX QcVo QcVp QbR9 QatU Qc5 QY QbE.
Theorem sload_head_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding Joint
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target
Layout.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & _ & _ & Al & _).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & Slot & Account).
pose proof(proj1(proj2 Before))as(Warm & Fields).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint)as Reads.
destruct(sload_dispatch_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib (ex_intro _ driver Path) (or_intror Early) PL KeyGap After O BA Low
Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key (or_introl Slot) Ptr Cell Account
Work Prefix Sep Loc Rows Before Fetch Call Warm Fields Reads)as(Post & Pins).
destruct(readable_sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib (ex_intro _ driver Path) (or_intror Early) PL KeyGap After O BA Low
Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key (or_introl Slot) Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(Gt & Stack & _).
refine(reads_to_head t ev rec bs pl rows n bo arr tx log builder msg fence first
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt))) Post Fr Lo Gap Stack _).
pose proof(sload_access_cells input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key Layout Fetch Call)as Cells.
unfold child_message_links,load_table;unfold gas_cell in Pins,Cells.
rewrite (Cells 168 (or_introl eq_refl)),(Cells 176 (or_intror eq_refl)),
(Pins 152 (or_introl eq_refl)),(Pins 160 (or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End QcVr.

Module Qcoq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi QEO QaL7 Qr8 Qs3 QsA QbX0 Qb5e QU Qbf QbF QIH Qb1 QbA QjA Qer QPZ QbD.
Import Qaxr QFo QWX QbXZ QaO5 Qas QY QT Qm6 Qav Qap QaT QaK Qak QqL QQ QaR Qa6 QcQ QbO Qab Qai QJ Qaa QN QG Qgo.
Import Qcq Qac.
Import QbAA QcdB QFl QrK QaE.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Import Q1g QmL QbYa QcVr Qp5 QrK QWX Q5i QatU Qaxr Qp9 Qap QdJ Qaz QMy.
Definition after_sload_reads:list N:=[85;240;241;242;244;245;250;255].
Lemma sload_partition i:List.In i after_transient ->i<>84 ->List.In i after_sload_reads.
Proof. unfold after_transient,after_sload_reads;cbn[List.In];intros H Ne;assert(84<>i)by congruence;tauto. Qed.

Theorem boundary_reads_sload input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(block_key_address bs)+64<=w2n log ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_sload_reads head edge ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_transient head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low KeyGap Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec (w2n op) 84)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem (sload_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
pose proof(Qav.declaration_base guestAst _ s0 D)as Base.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx & Targets & kb & Early & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(joint_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) a Frame
(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
assert(Ka:FLOOKUP(globals a)evm_key_name=Some(ValWord kb))by(now rewrite(f_equal (@globals 64 _) Frame:globals a=globals x)).
destruct(sload_head_reads input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path Hit Time Funding J SP Nib PL Before After O BA Low KeyGap Early Fetch Run
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)
Ka ltac:(lia) (readable_same bs tx msg fence first x a Frame Targets)
(storage_layout_frame start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout))as(Ix & Warm).
split;intros;assumption.
Qed.
End Qcoq.

Module QcdC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi QEO QaL7 Qr8 Qs3 QsA QbX0 Qb5e QU Qbf QbF QIH Qb1 QbA QjA Qer QPZ QbD.
Import Qaxr QFo QWX QbXZ QaO5 Qas QY QT Qm6 Qav Qap QaT QaK Qak QqL QQ QaR Qa6 QcQ QbO Qab Qai QJ Qaa QN QG Qgo.
Import Qcq Qac.
Import QbAA QcdB QFl QrK QaE.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Import Q1g QmL QbYa QcVq Qcoq Qp5 QrK QWX Q5i QatU Qaxr Qp9 Qap QdJ Qaz QMy.
Definition after_store_reads:list N:=[240;241;242;244;245;250;255].
Lemma store_partition i:List.In i after_sload_reads ->i<>85 ->List.In i after_store_reads.
Proof. unfold after_sload_reads,after_store_reads;cbn[List.In];intros H Ne;assert(85<>i)by congruence;tauto. Qed.

Theorem boundary_reads_store input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n pl+64<=w2n bs ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(block_key_address bs)+64<=w2n log ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_store_reads head edge ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_sload_reads head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low Older Above Packet KeyGap Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec (w2n op) 85)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem (store_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
pose proof(Qav.declaration_base guestAst _ s0 D)as Base.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx & Targets & kb & Early & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(joint_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) a Frame
(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
assert(Ka:FLOOKUP(globals a)evm_key_name=Some(ValWord kb))by(now rewrite(f_equal (@globals 64 _) Frame:globals a=globals x)).
destruct(sstore_head_reads input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path Hit Time Funding J SP Nib PL Before After O BA Low Older Above Packet KeyGap Early Fetch Run
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)
Ka ltac:(lia) (readable_same bs tx msg fence first x a Frame Targets)
(storage_layout_frame start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout))as(Ix & Warm).
split;intros;assumption.
Qed.
End QcdC.

Module QbYb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QEO QcUV QaL7 QaB0 QTN Qs3 QaL2 Qp5 QbAA QWX QmL QrK Q1g QcdC Qgu Qas QT Qav QMy Qap QbF Qak QaE Qp9 Qb1 QbA QQ QaR QbO Qai QJ QN QG QdJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Definition after_destruct_reads:list N:=[240;241;242;244;245;250].
Lemma destruct_partition i:List.In i after_store_reads ->i<>255 ->List.In i after_destruct_reads.
Proof. unfold after_store_reads,after_destruct_reads;cbn[List.In];intros H Ne;assert(255<>i)by congruence;tauto. Qed.

Theorem boundary_reads_destruct input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n pl+64<=w2n bs ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->lo=w2n packet+96 ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall y,Qb1.driver_prefix head y ->enters_loop frame_guard y=true ->edge<=clock y ->banked_buffer_head start y) ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_destruct_reads head edge ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_store_reads head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low L0 FP FB Bank Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec (w2n op) 255)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem (destruct_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
pose proof(Qav.declaration_base guestAst _ s0 D)as Base.
destruct Origin as(x & y & Pr & On & Step & Next & Frame & Exit & Tick & Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx & Targets & Logs & kb & Early & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(joint_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) a Frame
(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
destruct(Bank y (Qb1.prefix_next head x y Pr On Step) Next ltac:(lia))
as(ev & rec & tail & root & stack & (St & _) & _).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)as Ga.
destruct(destruct_head_reads cell dir floor packet stop input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path Hit Time Funding ltac:(lia) Fetch Run After Before J (proj1(proj2 Ga))
(readable_same bs tx msg fence first x a Frame Targets)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x a Frame Logs)
(storage_layout_frame start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
L0 PL O BA Low SP Nib FP FB Ga (ex_intro _ ev(ex_intro _ rec(startup_stack_frame_eq y b ev rec Exit St))))as(Ix & Warm).
split;intros;assumption.
Qed.
End QbYb.

Module Qdp2.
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
Import QZx QGD QAk QY QT QU Qs6 Que QZ Qih QQ QcQ Qro QbE Qhf Qi0 Ql7 Qae.
Open Scope N_scope.

Theorem active_deletion_packet {F}(entry finish:state 64 F)root stack ev rec tail bs tx msg fence first key val v:
nested_frames root stack((ev,rec)::tail) ->mapped entry ->
packet_state entry ev rec tail ->reserved_chain entry bs tx msg fence first((ev,rec)::tail) ->
has_word entry(strlit "t")(load_table(memory entry)ev 136) ->
has_word entry(strlit "key")key ->FLOOKUP(locals entry)(strlit "value")=Some(Val val) ->
evaluate(function_body guestFn_htab_set,entry)=(Some(panSem.Return v),finish) ->
reserved_chain finish bs tx msg fence first((ev,rec)::tail) /\packet_state finish ev rec tail.
Proof.
intros N Me (Pk & Tf' & Sep) Cq Tl K V Set_.
pose proof Pk as(tab & keys & nodes & ord & cap & size & stride & Q136 & Re & Order & _).
pose proof(sep_instance entry ev tail tab keys nodes ord cap size stride Sep Q136 Re)as Sp'.
assert(T:has_word entry(strlit "t")tab).
{ unfold load_table in Tl;change(memory entry(ev+n2w 136)%w)with(gas_cell entry ev 136)in Tl;rewrite Q136 in Tl;exact Tl. }
destruct(ready_heap entry tab keys nodes ord cap size stride Re)as(hp & Hp & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
assert(Keep:forall x,w2n ev+88<=w2n x ->memory finish x=memory entry x).
{ intros x A;apply(deletion_step_keep entry finish tab keys nodes ord key x cap size stride val v Re Me T K V Set_);
[change(w2n heap_limit)with scratchStart;lia|unfold table_apart,seg_apart;repeat split;right;lia]. }
split;[|split;[|split]].
- destruct Cq as(owns & Rt & Res).
destruct(active_set_reserve entry finish bs tx msg fence first owns ev tab keys nodes ord cap size stride key val v Rt Fe Q136 Re Order
(Res ev rec(or_introl eq_refl))Me T K V Set_)as(Rt' & Act).
eexists;split;[exact Rt'|].
intros q r'[E|I] b len Seg;[injection E as E1 E2;subst q r';exact(Act b len Seg)|].
destruct(nested_records_above _ _ _ _ _ N q r' I)as(Above & Fq).
pose proof(full_pair entry q r'(Tf' q r' I))as(tq & ok & on & oo & oc & sz & st & Pq & _ & Oq & _ & Rq104 & _).
pose proof Oq as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fq as(_ & Rq & _);change scratchEnd with 2965299200 in Rq.
assert(Rs:relocated_segment entry q b len).
{ apply(relocated_back_five entry finish q tq b len Pq).
- apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I2;apply Keep;rewrite frame_slot_offset by(cbn in I2;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I2;intuition lia.
- exact Seg. }
destruct(Res q r'(or_intror I)b len Rs)as(O & A);split;[left;exact O|exact A].
- exact(full_table_set entry finish ev rec key val v Pk Me Fe Tl K V Set_).
- exact(active_set_keeps_tail entry finish root stack ev rec tail tab keys nodes ord cap size stride key val v hp N Tf' Hp Re Order Me T K V Sp' Set_).
- intros addr st A S H.
unfold gas_cell in A;rewrite Keep in A by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold gas_cell in Q136;rewrite Q136 in A;injection A as <-.
destruct(deletion_step entry finish tab keys nodes ord key cap size stride val v Re Me T K V Set_)as(Rf & _).
destruct(ready_stride finish tab keys nodes ord cap size stride Rf)as(S8 & Sb).
rewrite S8 in S;injection S as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
subst st.
exact(active_set_keeps_sep entry finish root stack ev rec tail tab keys nodes ord cap size stride key val v N Tf' Re Order Me T K V Sp' Set_).
Qed.
End Qdp2.

Module QbIO.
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
Import SourceSemantics Parameters.
Import Qdp2 QY QT QU Qs6 Que QnS Qdm QZ QbM Qaq QaK QqL QwW QQ QcQ QbO QbE QN Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Definition frame_keys:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
 
Lemma executing_stack_outer_keys {F}(s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->(w2n addr+8<=w2n rec+104 \/w2n ev<=w2n addr) ->memory t addr=memory s addr) ->
executing_stack_state s ev rec ->executing_stack_state t ev rec.
Proof.
intros (Lo & Roof & _) Gap Gk Mem ((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold active_child;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in *;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite (Upper 8 ltac:(lia)),(Upper 232 ltac:(lia));rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold active_child in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold active_child;rewrite !Gk by(cbn;tauto);split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Small;apply Mem;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold load_table in *.
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !K by lia.
Qed.
Theorem deletion_rj {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first key val v:
nested_frames root stack((ev,rec)::tail) ->mapped s ->
rj_inv o ev rec tail l bs tx msg fence first s ->
has_word s(strlit "t")(load_table(memory s)ev 136) ->
has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val val) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return v),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N M ((Ex & Pk & Place & L) & C & Obs) Tl K V Run.
destruct(active_deletion_packet s t root stack ev rec tail bs tx msg fence first key val v N M Pk C Tl K V Run)as(Ct & Pt).
pose proof(proj1 Pk)as(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & Rec & _).
assert(T:has_word s(strlit "t")tab).
{ unfold load_table in Tl;change(memory s(ev+n2w 136)%w)with(gas_cell s ev 136)in Tl;rewrite Pub in Tl;exact Tl. }
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.

assert(Low:scratchStart<=w2n rec).
{ destruct(proj2(proj2 Ex))as(ev' & rec' & A & B & _ & H & _).
pose proof(proj1(proj2(proj1 Ex)))as Cur;rewrite Cur in B;injection B as <-;exact H. }
assert(Keep:forall p,w2n rec<=w2n p ->(w2n p+8<=w2n rec+104 \/w2n ev<=w2n p) ->memory t p=memory s p).
{ intros p High Band;apply(deletion_step_keep s t tab ok on oo key p oc size stride val v R M T K V Run).
- change(w2n heap_limit)with scratchStart;lia.
- destruct Order as(Floor & O & N1 & Kt & Tab);unfold table_apart,seg_apart;lia. }
assert(Hi:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split;[exact Ct|]].
- split;[exact(executing_stack_outer_keys s t ev rec Fr Gap (htab_set_frame_keys s t _ (proj1 M) Run) Keep Ex)|].
split;[exact Pt|split;[intros base cap;rewrite !Hi by lia;exact(Place base cap)|now rewrite Hi by lia]].
- intros p H;rewrite <-(Obs p H);apply Keep.
all: destruct H as([(i & Small & ->)|Above] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia|lia].
Qed.
End QbIO.

Module Qa5V.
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
Import QaKH QbIO Qacl Qdy QY QT Qcm QaK QqL QH6 QQ Qg9 QcQ Qab Qbz Qan QJ QbE QN Qa7 Qc7 QhI Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem deletion_site_rj {F}(o h x t:state 64 F)root stack ev rec tail l bs tx msg fence first site args body ls rt ret:
mapped h ->active_child h ev ->nested_frames root stack ((ev,rec)::tail) ->
rj_inv o ev rec tail l bs tx msg fence first x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M Ev N J At Here (vs & Args & Look & Tick) Run.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj2(proj1 J))))as(tab & ok & on & oo & oc & size & stride & Slot & _).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qdy.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
refine(deletion_rj y t o root stack ev rec tail l bs tx msg fence first key (Word val) ret N Mu
(rj_inv_data o x y root stack ev rec tail l bs tx msg fence first N eq_refl eq_refl eq_refl J) _ K V Run).
unfold load_table;change(memory y(ev+n2w 136)%w)with(gas_cell x ev 136);rewrite Slot;exact T.
Qed.
End Qa5V.

Module Qdp3.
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
Import Qpu QaKH Qa1Y Qacl QaXN QaBa QaAj QaoS Qa5P QaFA QaNt QiY QGm QaVB QrK QLQ Qas QY QT QaW Qap QaT QZ Qih QaK Qcq Qa4 QQ Qa6 QcQ Qab Qai Qan QJ Qac QbE Qaa QN Qa7 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_body_buffer input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
placed_frame_buffer h ev ->placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(destruct_high_words input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
exact(upper_emit_call input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Packet Header
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call p Above).
- destruct(readable_destruct_deletion_input input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
assert(GL:call_global_check(strlit "frame_mem_ptr")(preserves_key(strlit "frame_mem_ptr") 22)opcode=true)by(vm_compute;reflexivity).
pose proof(full_globals_sound _ _(preserves_key_sound (strlit "frame_mem_ptr") 22)_ GL h t r (proj1(path_mapped _ _ _ _ M Hit)) Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Cells:forall off,List.In off [24;32;40] ->gas_cell t ev off=gas_cell h ev off).
{ intros off I.
assert(Small:off<=40)by(cbn in I;intuition lia).
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
refine(destruct_clear_flow h t ev r lower (ev+n2w off)%w (path_mapped _ _ _ _ M Hit) Eh Fr _ ltac:(lia) _ Run Flow Bound).
- intros i J E;apply(f_equal w2n)in E;cbn in I,J;rewrite Off,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L (ev+n2w off)%w ltac:(lia)). }
unfold placed_frame_buffer,load_table;unfold gas_cell in Cells.
rewrite Keep,(Cells 24 ltac:(cbn;auto)),(Cells 32 ltac:(cbn;auto)),(Cells 40 ltac:(cbn;auto));auto.
Qed.
End Qdp3.

Module Qa5W.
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

Import Qyo QT QU Qm6 Qee QaT Qcq Qa4 Qank QqL QQ QcQ QbO QaN QJ Qac QmC QN QEg QanQ QaF.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma destruct_chain_dispatch {F} main(start a out:state 64 F)root stack ev rec tail l bs tx msg fence first:
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 255)) ->mapped a ->
nested_frames root stack ((ev,rec)::tail) ->
(forall h y r,reached main start (function_body(simple2_decl 255))h ->
state_frame h=state_frame a ->evaluate(function_body(simple2_decl 255),h)=(r,y) ->finish_or_error r ->
rj_inv h ev rec tail l bs tx msg fence first y /\placed_frame_buffer y ev) ->
evaluate(frame_dispatch_call,a)=(None,out) ->
rj_inv a ev rec tail l bs tx msg fence first out /\placed_frame_buffer out ev.
Proof.
intros Site Fetch M N Body Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(P:=fun z:state 64 F=>rj_inv a ev rec tail l bs tx msg fence first z /\placed_frame_buffer z ev).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF (I & B);split;[exact(rj_frame x y a root stack ev rec tail l bs tx msg fence first N SF I)|].
change(placed_frame_buffer(state_frame y)ev);rewrite SF;exact B. }
set(en_d:=dispatch_entry a(n2w 255)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w 255)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Post:forall h y r,reached main start (function_body(simple2_decl 255))h ->
state_frame h=state_frame a ->evaluate(function_body(simple2_decl 255),h)=(r,y) ->finish_or_error r ->P y).
{ intros h y o V Eq B G.
destruct(Body h y o V Eq B G)as((X & C & Obs) & Buf).
split;[split;[exact X|split;[exact C|]]|exact Buf].
intros addr H;rewrite(Obs addr H);exact(f_equal(fun x=>memory x addr)Eq). }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en_d z 255 _ _ ret(simple2_route 255 (or_intror(or_introl eq_refl)))(simple2_fn 255 (or_intror(or_introl eq_refl)))(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en_d z 255 _ _ exn(simple2_route 255 (or_intror(or_introl eq_refl)))(simple2_fn 255 (or_intror(or_introl eq_refl)))(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)). }
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a out _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & HH & _)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(Pcl z u eq_refl (Transfer z _ Run eq_refl))as((Xu & Cu & Ou) & Bu).
assert(Mu:mapped u)by exact(mapped_preserved _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split;[exact(caught_reserved a u out root stack ev rec tail l bs tx msg fence first exn Mu N Xu Cu Ou Er Handler)|].
destruct(caught_handler_body u out exn(proj1 Mu)Er Handler)as(err & ls & z' & v & -> & Arg & Exc & End).
pose proof Xu as(((Evu & Curu & Emu & _) & _ & _) & _).
change(placed_frame_buffer(state_frame out)ev);rewrite End.
exact(exception_buffer (set_locals ls(dec_clock u)) z' ev rec err v Mu Emu Evu Curu Fe Gap Arg Exc Bu).
Qed.
End Qa5W.

Module Qa5X.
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

Import QdZ Qbl QiK Qacl QjU QHO QT Qm6 QZ Qb5 Qa4 QTM QY1 QqL QuT QXS QQ QcP QYO QcQ Qab Q6K QeM Qan QJ Qac Qag QjC QlY QN QanQ Qa7 Qao.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_chain_flow {F}(h t o:state 64 F)root stack ev rec tail l bs tx msg fence first r lower:
mapped h ->nested_frames root stack((ev,rec)::tail) ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
rj_inv o ev rec tail l bs tx msg fence first x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv o ev rec tail l bs tx msg fence first z) ->
rj_inv o ev rec tail l bs tx msg fence first h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Write J Run Good Time.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
set(Q:=rj_inv o ev rec tail l bs tx msg fence first).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E D B;exact(rj_inv_data o x y root stack ev rec tail l bs tx msg fence first N E D B)).
refine(mapped_lexical_check opcode h Q destruct_leaf destruct_calls M (fun x y _=>Transfer x y) _ _ destruct_checked r t J Run _).
- intros q Check x r0 z At Ix Body Flow.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Bt & _).
apply orb_true_iff in Check as[Check|Sq].
+ assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qag.read_only Qac.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r0 (lreach_code _ _ _ _ (proj1 M) At) Body)as Eq.
exact(Transfer x z Eq D Bt Ix).
+ destruct q;try discriminate Sq.
refine(rj_store_keep2 x z o root stack ev rec tail l bs tx msg fence first _ _ _ _ N Ix Body Flow).
unfold slot_write in *;destruct(frame_offset _)as[off|]eqn:E in Sq;[rewrite E|discriminate Sq].
apply andb_true_iff in Sq as[One Two];apply andb_true_iff;split;[apply orb_true_iff;right;exact One|exact Two].
- intros site f args Check Here x p ls rt r0 z L Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold destruct_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct Enter as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs p ls rt Lk(set_locals ls(dec_clock x)) z r0 (proj1 Mx) Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Bt & _);exact(Transfer x z Eq D Bt Ix).
+ assert(K:stack_effect f=true \/f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund").
{ apply member_name_in in Gas;destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]];[left|left|left|right;right|right;left];vm_compute;reflexivity. }
destruct K as[Se|[->| ->]].
* destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation opcode h root stack ev rec tail l bs tx msg fence first M N site f args Se Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz & Cz).
destruct(banked_stack_invocation opcode h o ev rec site f args M Fr Gap Se Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_ & Oz).
exact(conj Lz(conj Cz Oz)).
* exact(slot3_invocation_rj opcode h o root stack ev rec tail l bs tx msg fence first(strlit "charge_state_gas")_ _ _ state_charge_leaves M N charge_lookup
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw charge_globals site args Here x p ls rt r0 z At Ix Enter Body Fl).
* exact(slot3_invocation_rj opcode h o root stack ev rec tail l bs tx msg fence first(strlit "credit_state_gas_refund")_ _ _[strlit "min"]M N credit_lookup
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw credit_globals site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Mask;subst f.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look (set_locals ls(dec_clock x)) z ex (proj1 Mx) Body). }
pose proof Enter as(vs & A & Lookup & _).
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as Eb;subst p.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1(proj1(proj1 Ix)))).
pose proof(masked_actual_key(set_locals ls(dec_clock x))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev _(proj1 Mx)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame x(set_locals ls(dec_clock x))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock x))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros addr[X|[X|(j & Offset & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in Offset;intuition lia);cbn in Offset;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
exact Iz.
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))destruct_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet Enter Body Fl)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here Enter)as Into.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Into Run Body)as Bound.
exact(Write site f args x p ls rt v z W L Here Ix Enter Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qa5X.

Module Qdp4.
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
Import QbW QaW Qax QagS QKU QdT Qcv QbR QQ Qf2 QgR QgK QJ QaP Qcf Q7S QN.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import ListNotations.
Definition query_helpers:=ext_scratch_helpers++map strlit
["u256_is_zero";"acct_is_empty";"u256_lt";"u256_sub";"acct_copy";"u256_add";"htab_item";"htab_del";"jdel";"destroy_storage";"jset";"set_account";"destroy_account";"modify_state_commit"].
Definition query_calls:=Eval vm_compute in fold_left add_arena_routine query_helpers ext_scratch_seed.
Definition query_body_ok (p:prog 64):=
arena_check query_calls p &&
forallb(fun k=>call_global_check k (enabled(checked_keys k))p)
(map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"]) &&
check_marks [] p &&writes_other_heap p &&excludes_site mem_init_mark after_memory_init p.

Lemma query_checks f : List.In f (map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"]) ->
match FLOOKUP guest_table f with Some(_, (p,_))=>query_body_ok p |None=>false end=true.
Proof. intros [<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.

Theorem query_globals {F}(x z:state 64 F) f args body ls rt v sp:
mapped x ->
List.In f (map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"]) ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
scratch_value sp(globals x) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) /\
(forall low,allocated_through low(globals x) ->allocated_through low(globals z)).
Proof.
intros M Name (vs & A & L & _) Run Sp.
pose proof(query_checks f Name)as Check.
unfold lookup_code in L;rewrite(proj1 M)in L.
destruct(FLOOKUP guest_table f)as[[params [b sh]]|];[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
unfold query_body_ok in Check;repeat rewrite andb_true_iff in Check.
destruct Check as((((C & G) & H) & W) & E).
set(y:=set_locals ls(dec_clock x))in *.
split.
- intros key In.
destruct(in_app_or (map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"]) [strlit "scratch_ptr"] key In)as[I|[<-|[]]].
+ rewrite forallb_forall in G.
exact(full_globals_sound _ _(@checked_keys_sound F _)_ (G key I) y z _ (proj1 M) Run).
+ pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) query_helpers ext_scratch_seed (ext_scratch_seed_env sp))as Env.
transitivity(Some(ValWord sp));[exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ C y z _ M Sp Run Logic.I)|symmetry;exact Sp].
- intros low Init;exact(returning_marked_heap_floor _ y z low v (proj1 M) H W E Init Run).
Qed.
End Qdp4.

Module QaZl.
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
Import QkH Qjw QRO QaDe QiY QaxO QxP Qa3b QT QU Qap Qi5 QcP Qai QJ Qag Qaa Qbh QaH QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem readable_getter_relocation input ctxt initial k (s t:S) key lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->has_word s(strlit "addr")key ->readable_key bs tx msg fence first s key ->
w2n sponge_frontier<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
relocation_step s t bs tx msg fence first.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u /\relocation_step s u bs tx msg fence first).
refine(proj2(returning_account_frame_k input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj (proj1 I) (relocation_frame s s bs tx msg fence first eq_refl)) _ _ _ _ Call)).
- intros u w Frame (L & Read).
exact(conj(proj1(peers_frame bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(relocation_trans s u w _ _ _ _ _ Read (relocation_frame u w _ _ _ _ _ Frame))).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Live & Read) F.
pose proof(runtime_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
exact(conj Post (relocation_trans s u w _ _ _ _ _ Read (relocation_heap u w _ _ _ _ _ hp next F))).
- intros en last rv At Fr Ad (L & Read) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(lookup_indexes_data s en bs pl rows n bo arr tx log builder msg fence first I
(f_equal (@memory_globals _)Fr)(f_equal (@memaddrs 64 _)Fr)(f_equal (@be 64 _)Fr))as(_ & Cache & Ix).
assert(Step:relocation_step en last bs tx msg fence first).
{ destruct Key as[Key|Created].
+ assert(Mode:lookup_key en bs tx key).
{ destruct Key as[Low|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first key
(conj L(conj Cache Ix)) Low)|now left]. }
destruct(key_facts_of_lookup en bs tx key Ix Mode)as(Tx & Bl).
exact(optional_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L).
+ destruct(created_key_reads en bs tx msg fence first key
(created_key_keep s en _ _ _ _ _ _ (fun X V=>proj1(relocation_frame s en bs tx msg fence first Fr X V)) Created)
Ix)as(Tx & Bl).
exact(resident_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L). }
exact(conj (proj1(Step _ L)) (relocation_trans s en last _ _ _ _ _ Read Step)).
Qed.
End QaZl.

Module Qa1Z.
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
Import QkH Qpu QaG5 Qbe4 Q2V QaWx Qbz3 QaZl QbiP QRO QbAj QiY QbgH Qbz6 QxP Qbz7 Qc1 QjU QT QU Q2f Qav Qap QaT QZ Qak Qq1 Qi5 QQ QcP Qa6 QcQ Qp3 Qab Qai Qan QJ Qac Qaa QN Qha Qa7 QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Lemma destruct_record_witness input ctxt initial k main start (h o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
reached main start frame_dispatch_call o ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,w2n rec<=w2n p ->scratchStart<=w2n p /\w2n rec<=w2n p /\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
returning_witness_read_cell q x p.
Proof.
intros D boot Sys Hit U P Site Eq (N & ((Exec & Packet & Bank & Slot) & _) & _) Time p Above.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(frame_dispatch_call,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (reached_subrun_clock _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(cut_dispatch_arenas boot o lower M (declaration_base _ _ _ D) U P
(reached_trans _ _ _ _ _ _ Sys Site) Cut)as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
pose proof Exec as(_ & (base & cap & top & _ & _ & T & Le & _) & _).
rewrite Sp in T;injection T as <-.
destruct(nested_frame_geometry _ _ _ N)as(((Pf & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(proj2(proj2 Exec))as R.
destruct R as(e & r & _ & R & _ & Lo & _).
pose proof(proj1(proj2(proj1 Exec)))as Cur;rewrite Cur in R;injection R as <-.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(destruct_witness_cell input ctxt initial k h p lower D U P (reached_trans _ _ _ _ _ _ Sys Hit) Hi).
rewrite(f_equal (@globals 64 _) Eq:globals h=globals o);exists fp,sp;auto.
Qed.

Definition destruct_queries:=List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"].
Theorem destruct_relocation input ctxt initial k main start (o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->

forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f destruct_queries ->lreach opcode h site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n rec<=w2n p ->memory z p=memory x p /\relocation_step x z bs tx msg fence first.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal.
destruct(nested_frame_geometry _ _ _ (proj1 Bo))as((Fr & Gap & _) & _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(destruct_record_witness input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High & Place & Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(bal_inv_frame o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|[]]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(frozen_destruct_warm y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx (bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)as(_ & Frame & Keep).
split;[exact(Keep addr High)|].
exact(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl)
(warm_relocation y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx
(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)).
- destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:separated_block_account_key bs (ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:lookup_key y bs tx (ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(paid_low_key y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(key_facts_of_lookup y bs tx _ (proj2(proj2 Ty)) Mode)as(Tx & Bl).
split.
2:{ exact(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl)
(alive_relocation input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Tx Bl eq_refl (proj1 Ty))). }
exact(header_alive y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx (proj1 Ty) Tx eq_refl High Safe Call).
- destruct(readable_getter_inputs input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(lookup_indexes_data x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
split.
2:{ exact(relocation_trans x c z _ _ _ _ _ (relocation_frame x c _ _ _ _ _ eq_refl)
(readable_getter_relocation input ctxt initial k c z key lower bs pl rows n bo arr tx log builder msg fence first v
D (reached_trans _ _ _ _ _ _ Visit Into) U P Tc eq_refl
(readable_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) Key)
Floor Call Bound)). }
exact(readable_getter_watch input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) Mx Tc key
(readable_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) Key)
eq_refl High Safe Call).
- destruct(readable_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(conj(Keep addr High Safe)(proj2 Cov)).
Qed.
End Qa1Z.

Module Qdp5.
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
Import QxP QI1 QY QZ Qaq Qih QKU QqL QcQ QbO QpQ QaP Qhf Qi0 QN Qam QIr Ql7.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Theorem relocation_invariant {F}(en z o:state 64 F)root stack ev rec tail l bs tx msg fence first (sp:word 64):
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->
memaddrs z=memaddrs en ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals en)k) ->
(forall low,allocated_through low(globals en) ->allocated_through low(globals z)) ->
w2n sp<=w2n rec ->(forall a,w2n sp<=w2n a ->memory z a=memory en a) ->
relocation_step en z bs tx msg fence first ->
rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx & (owns & Rt & Res) & Ox) Dom Gk Grow SpRec High Step.
destruct(Step owns Rt)as(ROz & Keep).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->contained_word b len a ->memory z a=memory en a)
by(intros b len a Ob Mb Cw;exact(Keep b len Ob Mb a Cw)).
pose proof Lx as(Sx & Px & _).
pose proof Px as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r,List.In(p,r)((ev,rec)::tail) ->frame_record p /\w2n sp<=w2n r /\pair_packet en p r).
{ intros p r[E|I].
- injection E as <- <-;exact(conj Fe(conj SpRec(full_pair en ev rec Act))).
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(full_pair en p r(Tl p r I))]]. }
assert(Hdr:forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,gas_cell en p 136=panSem.Word tab ->
w2n sp<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r I tab T;destruct(Frames p r I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite T in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & E);lia. }
destruct(packet_hp en ev rec tail Px)as(hp & Hp).
split.
- apply(xinv_high_update en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+ exact Grow.
+ intros a A;destruct(active_cell_shape_hp en ev rec hp a(full_pair en ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
* destruct(packet_heap_reserved en ev rec hp a(full_pair en ev rec Act)Fe Hp A Below)as(b & len & Rs & Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r b len I Rs a Cw;destruct(Res p r(or_intror I)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
- split.
+ exists owns;split;[exact ROz|].
intros p r I b len Rsz.
destruct(Frames p r I)as(Fp & Sr & Pp).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab & keys & nodes & ord & cap & T136 & _).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' & k1 & n1 & o1 & c1 & z1 & t1 & P136x & D1 & Order & W1 & Rb & L1);pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
assert(P136:gas_cell en p 136=panSem.Word tab)by(unfold gas_cell in *;rewrite<-K136;exact T136).
destruct(Hdr p r I tab P136)as(Ht & Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(relocated_back_five en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r I b len Rse)as(Ob & Mb);exact(conj Ob Mb).
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite frame_slot_offset by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End Qdp5.

Module Qa5Y.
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
Import Qpu Qdp4 Qa1Z QiY Qdp5 QT Qap QaT QqL QQ Qa6 Qab Qai Qan QJ Qac QN Qha Qa7 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_query_rj input ctxt initial k main start (o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->

forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f destruct_queries ->lreach opcode h site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv o ev rec tail l bs tx msg fence first x ->
rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound J.
pose proof(destruct_relocation input ctxt initial k main start o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound)as Keep.
destruct(proj1(proj2(proj1(proj1 J))))as(base & cap & sp & _ & _ & Sp & Le & _).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Map Hit)(lreach_reached _ _ _ _ At))as Mx.
destruct(query_globals x z f args body ls rt v sp Mx Name En Call Sp)as(Keys & Grow).
exact(relocation_invariant x z o root stack ev rec tail l bs tx msg fence first rec
(proj1 Bo) J (proj1(evaluate_invariants _ _ _ _ Call)) Keys Grow (N.le_refl _)
(fun p H=>proj1(Keep p H))(proj2(Keep rec(N.le_refl _)))).
Qed.
End Qa5Y.

Module Qdp6.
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
Import Qpu Qa5V Qdp3 Qa5W Qa5X Qa5Y Qa1Z QaoS QiY QGm QrK QLQ Qas QT Qm6 Qap QaT QaK Qcq QqL QQ Qa6 Qab Qai Qan QJ QaY Qac QN Qa7 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_chain_ready input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
placed_frame_buffer s ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
rj_inv s ev rec tail l bs tx msg fence first x ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv s ev rec tail l bs tx msg fence first z) ->
forall t,evaluate(frame_dispatch_call,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Emit t Call.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
pose proof(proj1 B)as N.
refine(destruct_chain_dispatch main start s t root stack ev rec tail l bs tx msg fence first Site Fetch
(path_mapped _ _ _ _ M Site) N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(reached_return_time _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(destruct_body_buffer input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log h y r Hit Eq Run Flow Low _).
change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(destruct_chain_flow h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _
(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq (proj1(proj2 B))) Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(destruct_query_rj input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal
h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4: exact(Q ltac:(cbn[Qa1Z.destruct_queries map In];auto) At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(deletion_site_rj s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X & C & Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.
End Qdp6.

Module Qdp7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbHN QaxM Qju QjZ QY QT Qah Qazh Qa9D Qax Qcm QZ Qaq Qih QaK QLC QQ Qt6 Qpg Qab QgR Qfq Qaf Qan QJ QaP QN Qad3 QG Qad Qae.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Local Opaque evaluate guest_table guestAst.

Theorem emitter_protected_packet input ctxt s0 k en t ev rec hp rv (P:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->full_packet en ev rec ->
(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
P(ev+n2w 88)%w ->owned_merge_log en ev P ->
(forall a,owned_packet_cell en ev a ->P a \/scratchStart<=w2n a) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
full_packet t ev rec /\forall a,P a ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Range P88 Layout Owned Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append_mg en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- pose proof(f_equal fst Same:memory t=memory en)as Mem;pose proof(f_equal snd Same:globals t=globals en)as Gl.
split;[|intros;rewrite Mem;reflexivity].
apply(full_packet_frame en t ev rec Pk(mapped_addrs en t Me(mapped_preserved _ _ _ _ Run Me))).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(ProofBatch0082.Qazh.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) ProofBatch0082.Qazh.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ProofBatch0082.Qazh.ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Here:calls_here ProofBatch0082.Qazh.log_site(strlit "log_append")ProofBatch0082.Qazh.log_args)by(split;reflexivity).
assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(emitter_prefix_scratch input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).

assert(Px:owned_merge_log x ev P).
{ pose proof Layout as(l & data & n & cap & Slot & (Data & Len & Size) & Above & Gap & Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold gas_cell;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold vector_words,gas_cell;repeat split;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.Qazh.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.Qazh.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/scratchStart<=w2n p)
by(intros p I;specialize(Range p I);lia).
destruct(append_scratch_protected (set_locals ls(dec_clock x)) z ev entry h v P Mx Fr Ptr
(proj2 Bound) Band P88 Px Name Log Ex)as(_ & K).
pose proof(f_equal fst Same:memory t=memory z)as Mem;pose proof(f_equal snd Same:globals t=globals z)as Gl.
assert(Whole:forall a,P a ->memory t a=memory en a).
{ intros a A;destruct(Range a A)as[Lo|High].
- refine(emitter_older_word input ctxt s0 k en t ev hp rv a D M Enter Fr Ev H Hi Lo _ Run).
destruct Layout as(ld & data & n & cap & Slot & Vec & Low & Gap & Pos & Fit & End & Sep).
exists ld,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))))).
intros p [->| ->];apply Sep;assumption.
- rewrite Mem,K by exact A;exact(Keep a High). }
split;[|exact Whole].
assert(Active:full_packet x ev rec).
{ apply(full_packet_frame en x ev rec Pk(mapped_addrs en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold heap_ptr_at in H;rewrite H in H0;injection H0 as <-;lia.
- intros a A;destruct(Owned a A)as[I|High];[|exact(Keep a High)].
pose proof(Whole a I)as W;rewrite Mem,K in W by exact I;exact W. }
pose proof(full_log_append(set_locals ls(dec_clock x)) z ev rec entry h v Active Mx Fr Ptr (proj2 Bound) Name Log Ex)as Pz.

apply(full_packet_frame z t ev rec Pz(mapped_addrs z t(mapped_preserved _ _ _ _ Ex Mx)(mapped_preserved _ _ _ _ Run Me))).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
Qed.
End Qdp7.

Module Qa5Z.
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
Import Base Classical.
Import QaAN Qdp7 QI1 QY QT QaW QwD Qh3 QZ Qih QqL QUK Q1m QQ QcQ Qt6 Qpg Qab QJ QaP Qhf Qi0 QaQ QN QG QIr Qad Ql7 Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Theorem emitter_chain input ctxt s0 k s t o root stack ev rec tail l bs tx msg fence first rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start (function_body guestFn_emit_transfer_log)s ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
(forall hp owns,runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
append_slot_apart s s ev hp bs tx msg owns tail) ->
evaluate(function_body guestFn_emit_transfer_log,s)=(Some(panSem.Return rv),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros D start Map Enter N ((Sx & Px & Plx & L88) & (owns & Ren & Res) & Obs) Slots Run.
pose proof(path_mapped _ _ _ _ Map Enter)as M.
pose proof Ren as(cursor & _ & _ & _ & Hc & Ac & Lim & _).
pose proof(Slots cursor owns Ren Hc)as Apart.
pose proof Px as Pen.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Sx)as Rlo.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Px as(Act & Tl & Asep).
pose proof Act as(tab & keys & nodes & ord & cp & size & stride & P136 & Rd & Order & Own & Rb & Lh & Cl).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
change(w2n heap_limit)with scratchStart in Lim.
pose proof(heap_frozen_below s cursor bs tx msg fence first owns ev rec tail Ren Hc Pen)as Below.
set(P:=append_keep s s ev rec tab cursor bs tx msg owns tail).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[(off & O & ->)|[Hf|Hev]]].
- right;rewrite Off by lia;lia.
- right;rewrite Off by lia;lia.
- destruct(deletion_log_band s ev cursor tab keys nodes ord cp size stride Hc Rd Order a B)as[X|X];[left;exact X|right;exact(proj1 X)].
- right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- left;pose proof(Below a Hf);lia.
- right;lia. }
assert(Hbig:owned_merge_log s ev P)by exact(append_big_owned s s ev rec tail cursor bs tx msg fence first owns tab Fe Rlo Ren Hc Pen Act P136 Apart).
assert(P88:P(ev+n2w 88)%w)by(right;right;right;rewrite Off by lia;lia).
change scratchStart with(w2n heap_limit)in Lim.
assert(Owned:forall a,owned_packet_cell s ev a ->P a \/scratchStart<=w2n a).
{ intros a [(tb & T & Del)|(ld & L & i & I & ->)].
- rewrite P136 in T;injection T as <-;left;left;exact Del.
- destruct Own as(ld' & data & n & cap & Slot & Vec & Low & Gap' & _).
rewrite L in Slot;injection Slot as <-;right;rewrite frame_slot_offset by(pose proof(w2n_lt ev);cbn in I;lia);lia. }
destruct(emitter_protected_packet input ctxt s0 k s t ev rec cursor rv P D Map Enter Fe
(proj1(proj1 Sx)) Hc Lim Act Band P88 Hbig Owned Run)as(Final & Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;right;exact A).
assert(Kg:forall name,List.In name append_kept_keys ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ assert(Ok:forallb(fun key=>call_global_check key (preserves_key key 12)(function_body guestFn_emit_transfer_log))append_kept_keys=true)
by(vm_compute;reflexivity).
rewrite forallb_forall in Ok;intros name I;exact(full_globals_sound _ _ (preserves_key_sound name 12) _ (Ok name I) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
destruct(transfer_log_frontier s t _ cursor rv (or_introl eq_refl) M Hc Ac Lim Run)as(stop & Hst & Ast & Lo1 & Hi1).
assert(Grow:forall low,allocated_through low(globals s) ->allocated_through low(globals t)).
{ intros low(h & Hh & L1 & U1);exists stop;split;[exact Hst|unfold heap_ptr_at in Hc;rewrite Hc in Hh;injection Hh as <-;lia]. }
assert(Kfive:forall pp q,List.In(pp,q)((ev,rec)::tail) ->forall tp,gas_cell s pp 136=panSem.Word tp ->
memory t(pp+n2w 136)%w=memory s(pp+n2w 136)%w /\forall i,List.In i[32;40;48;80] ->memory t(tp+n2w i)%w=memory s(tp+n2w i)%w).
{ intros pp q I tp T.
destruct I as[Eq|I].
- injection Eq as E1 E2;subst pp q;rewrite P136 in T;injection T as <-.
split;[apply Kev;rewrite Off by lia;lia|].
intros i Ii;apply Keep;left;right;right;left.
rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- destruct(nested_records_above _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(full_pair s pp q(Tl pp q I))as(tq & ok & on & oo & oc & sz & st & Q136 & _ & Oq & _ & Rq & _).
rewrite T in Q136;injection Q136 as <-.
pose proof Oq as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roofq & _);change scratchEnd with 2965299200 in Roofq.
split;[apply Kev;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kev;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
split;[split;[|split;[split;[|split]|split]]|].
- apply(executing_stack_keys s t ev rec Fe Gap);[intros key I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;right;left;exists off;split;[exact O|reflexivity].
- exact Final.
- intros pp q I;apply(full_packet_frame s t pp q(Tl pp q I)Dom Grow).
intros a A.
destruct(nested_records_above _ _ _ _ _ N pp q I)as(Above & Frq).
destruct(packet_hp s ev rec tail Px)as(hps & Hps).
pose proof(full_pair s pp q(Tl pp q I))as(tq0 & ok0 & on0 & oo0 & oc0 & sz0 & st0 & Q0 & _ & Oq0 & _ & Rq0 & _).
pose proof Oq0 as(Q01 & Q02 & Q03 & Q04 & Q05).
pose proof Hps as Hq;unfold heap_ptr_at in Hq,Hc;rewrite Hc in Hq;injection Hq as <-.
destruct(active_cell_shape_hp s pp q cursor a(full_pair s pp q(Tl pp q I))Frq Hps A)as[X|[X|[->| ->]]].
+ destruct(packet_heap_reserved s pp q cursor a(full_pair s pp q(Tl pp q I))Frq Hps A X)as(b & len & Rs & Cw).
apply Keep;right;right;left;right;exists pp,q,b,len;exact(conj I(conj Rs Cw)).
+ apply Kev;lia.
+ apply Kev;pose proof Frq as(Fq & Rq' & _);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Kev;pose proof Frq as(Fq & Rq' & _);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros tb sd T Sd Small pp q b len I Seg a Cw.
assert(Tb:gas_cell s ev 136=panSem.Word tb)by(unfold gas_cell in *;rewrite<-(Kev(ev+n2w 136)%w ltac:(rewrite Off by lia;lia));exact T).
rewrite P136 in Tb;injection Tb as <-.
assert(Hdr:forall i,i<88 ->gas_cell t tab i=gas_cell s tab i).
{ intros i I0;unfold gas_cell;apply Keep;left;right;right;left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(clear_transfer s t tab sd a Hdr).
assert(T8:gas_cell s tab 8=panSem.Word(n2w sd))by(rewrite<-Hdr by lia;exact Sd).
pose proof(full_pair s pp q(Tl pp q I))as(tq & ok & on & oo & oc & sz & st & Q136 & _).
destruct(Kfive pp q(or_intror I)tq Q136)as(K136 & Kh).
exact(Asep tab sd P136 T8 Small pp q b len I(relocated_back_five s t pp tq b len Q136 K136 Kh Seg)a Cw).
- intros b0 c0 B0 C0;apply Plx;unfold gas_cell in *;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
- unfold gas_cell in *;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split.
+ refine(chain_from_entry s t cursor stop bs tx msg fence first ((ev,rec)::tail) owns Ren Res
(tail_full_push s ev rec tail Act Tl) Hc Hst Ast (conj Lo1 Hi1) _ _ Dom Be _ Kfive).
* apply Kg;cbn;tauto.
* apply Kg;cbn;tauto.
* intros a A;apply Keep;right;right;left;left;exact A.
+ intros a H;rewrite <-(Obs a H);destruct H as([A|A] & _);[apply Keep;right;left;exact A|apply Kev;lia].
Qed.
End Qa5Z.

Module Qa50.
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
Import Qa8k QQJ QxP QGm QZ QqL QUK QcQ Qro Qhf QaQ QN Qad Ql7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

Lemma emitter_slots {F}(s x:state 64 F) root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->packet_state s ev rec tail ->
rj_inv s ev rec tail l bs tx msg fence first x ->
reserved_log s bs tx msg fence first ev ->log_tail_apart s ev tail ->
relocation_step s x bs tx msg fence first ->log_header_frame s x ev ->
forall hp owns,runtime_tables_owning x bs tx msg fence first owns ->heap_ptr_at x hp ->
append_slot_apart x x ev hp bs tx msg owns tail.
Proof.
intros N (_ & Tl & _) ((_ & Px & _ & L) & _ & Obs) Res Apart Step (Pub & Words) hp owns Rt H.
assert(Rx:reserved_log x bs tx msg fence first ev).
{ intros q data cap Slot Data Cap Small Low.
rewrite Pub in Slot;rewrite (Words q Slot 0 ltac:(cbn;auto))in Data;rewrite (Words q Slot 16 ltac:(cbn;auto))in Cap.
destruct(Res q data cap Slot Data Cap Small Low)as(G & own & T & O).
exact(conj G(ex_intro _ own(conj(proj1(Step own T))O))). }
assert(Ax:log_tail_apart x ev tail).
{ intros q data cap Slot Data Cap Small Low p r base len I Seg.
rewrite Pub in Slot;rewrite (Words q Slot 0 ltac:(cbn;auto))in Data;rewrite (Words q Slot 16 ltac:(cbn;auto))in Cap.
apply(Apart q data cap Slot Data Cap Small Low p r base len I).
destruct(nested_records_above _ _ _ _ _ N p r I)as(High & Fr).
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(Tl p r I)as(tab & ok & on & oo & oc & size & stride & T & _ & (O1 & O2 & O3 & O4 & O5) & _ & B & _).
assert(Keep:forall a,w2n ev+280<=w2n a ->memory x a=memory s a).
{ intros a A;apply Obs;split;[now right|intro E;rewrite E in A;rewrite frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia]. }
refine(relocated_back_five s x p tab base len T _ _ Seg).
- apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i J;apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia. }
pose proof Rt as(h & _ & _ & _ & Top & _ & Limit & _).
unfold heap_ptr_at in Top;pose proof H as Hp;unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
destruct(reserved_frozen_log x ev rec tail l bs tx msg fence first hp owns Px L Rx Ax Rt H Limit)
as(d & n & c & _ & _ & (Data & _ & Cap) & Pos & _ & _ & _ & End & Clear).
pose proof(proj1 Px)as Act.
intros l0 data count cap Slot (D & _ & C) Fit Low.
rewrite L in Slot;injection Slot as <-.
rewrite Data in D;injection D as <-.
rewrite Cap in C;injection C as Eq.
assert(Small:cap<dimword 64 /\c<dimword 64)by(pose proof(w2n_lt l);lia).
rewrite !N.mod_small in Eq by lia;subst cap.
split.
- destruct Act as(tab & keys & nodes & ord & max & size & stride & _ & _ & _ & _ & _ & _ & Cl).
destruct(proj2(Cl l d c L Data Cap (proj2 Small))Low (c-1)ltac:(lia))as((cursor & _ & Bound & Bounded) & _).
change(w2n cursor<=scratchStart)in Bounded;lia.
- intros a A;exact(proj2(Clear a A)).
Qed.
End Qa50.

Module Qdp8.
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
Import Qpu Qdp6 QaBa QaLm Qa5Z Qa50 QaAj QaoS QQJ QaFA QiY QxP QGm QrK QLQ QjU Qas QT Qm6 Qap QaT Qcq Qak QqL QQ Qa6 Qab Qai QJ Qaa QN Qa7 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_chain_complete input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
placed_frame_buffer s ev ->
log_tail_apart s ev tail ->
forall t,evaluate(frame_dispatch_call,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Apart t Call.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
pose proof(proj1 B)as N.
refine(destruct_chain_ready input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(emit_relocation_step input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.
pose proof(readable_emit_prefix_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b site args lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
pose proof(proj1(proj1(proj2 B)))as X.
pose proof(watch_header s x ev l (proj2(proj2(proj2 X))) (fun p W=>proj2(Prefix p W)))as Header.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Hit)(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain _ _ _ D)).
exact(emitter_chain input ctxt initial k y z s root stack ev rec tail l bs tx msg fence first v
D Map (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) N
(rj_frame x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)
(emitter_slots s y root stack ev rec tail l bs tx msg fence first N (proj1(proj2 X))
(rj_frame x y s root stack ev rec tail l bs tx msg fence first N eq_refl J) Log Apart
(relocation_trans s x y _ _ _ _ _ Rel (relocation_frame x y _ _ _ _ _ eq_refl)) Header) Run).
Qed.
End Qdp8.

Module Qdp9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qpu QEO Qdp8 Qabj QcUV QbiX QQJ QaB0 QTN Qs3 QbAz QzI Qp5 QWX QmL QbX1 QbeS QrK Q1g Qgu Qas QT Qav QMy Qap QaT Qfm Qbf QbF QcY Qaj QaK Qak Qeq Qtm QaE Qp9 Qb1 QbA QQ QaR QdF Qab Qai QaN QrD QJ Qaa QN QG QaF Qaz QdJ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import Ast.
Import ListNotations.

Lemma destruct_packet_iteration input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
lower<=edge ->edge<clock x ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
readable_launcher bs tx msg fence first x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
~log_conflict (dec_clock x) ->lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cleanup_step (dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 255)) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_ & _ & Joint).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(shrinking_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Past))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.

pose proof(declaration_base guestAst _ s0 D)as Base.
assert(FromHead:reached driver head frame_dispatch_call en).
{ refine(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl Joint)as Je.
pose proof(readable_same bs tx msg fence first x en eq_refl Targets)as Ready.

pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)as Good.
pose proof(proj1(proj2 Ge))as Orders.
pose proof(proj1(proj1(proj1 J)))as(E & R & _).
pose proof Je as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
set(builder:=BuilderKeyBuffer buf).
assert(B:bal_inv en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en)
by exact(conj N(conj J(conj(conj(proj1(proj1(proj1 J))) L)Ix))).
assert(Apart:log_tail_apart en ev tail).
{ intros q data cap Q Data Cap Small LowD p r b len I Seg;apply NNPP;intro Bad.
apply Clear;exists ev,rec,tail;split;[exact Cs|].
exists q,data,cap,p,r,b,len;exact(conj Q(conj Data(conj Cap(conj Small(conj LowD(conj I(conj Seg Bad))))))). }
pose proof(proj1 Ready ev E)as Loc.
pose proof(proj1(proj2 Ready))as Marks.
destruct(destruct_chain_complete input ctxt s0 k main sys en start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Sys U P (path_mapped _ _ _ _ M Sys) Here Fetch B Loc Order ltac:(lia) TimeSys Len Orders Marks
(proj1(proj1 Good)ev E) Buf Apart u Call)as(Post & PlacedU).
split;[exact(conj Post PlacedU)|split].
- refine(destruct_head_reads cell dir floor packet stop input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path FromHead TimeSys _ ltac:(lia) Fetch Call After Before Je Orders Ready Good Len
L0 PL O BA Low SP Nib FP FB Ge (ex_intro _ ev(ex_intro _ rec(proj1(proj1(proj1 Post)))))).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- right;intros items Rows.
pose proof(destruct_layout_preserved en bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys u lower root stack ev rec tail l aa ak D Sys Here U P TimeSys ltac:(lia) Before After Orders Marks Good Len
B Loc Order Fetch Call)as Advance.
destruct(destruct_common_rows en bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Len Good E)
as(ws & item & initial & Placed & (Gap0 & Safe) & Live0 & Prefix).
destruct(floored_rows_meet en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial items Live0 Rows)
as(kept & Common & Sub).
exists kept;split;[|intros q I;exact(proj2(Sub q I))].
refine(proj1(Advance ws item kept Placed (conj _ (fun parent A q I=>Safe parent A q (proj1(Sub q I)))) Common Prefix)).
intros b len d width I Sg;refine(Gap0 b len d width _ Sg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r & Ir & Sg2)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg2).
Qed.
End Qdp9.

Module QcB8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qpu QEO Qs3 QzI QFo QWX QbnM QbXZ QbX1 QbX0 QbDK QrK Q1g Qgu Qas QY QT Qap QaT Qfm Qbf QbF QcY Qaj QaK Qcq Qak Qeq Qtm QaE Qb1 QbA QQ QaR QdF Qab Qai QaN QrD QJ Qac Qaa QN QG QaF Qgo.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import Ast.
Import ListNotations.

Lemma resident_self_packet input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
lower<=edge ->edge<clock x ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
transaction_fields_after_record x tx ->readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cleanup_step (dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 71)) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Fields Read Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_ & _ & Ix0 & W0 & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(account_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl (conj Ix0 W0))
as(Ix & child & r & aa & ak & Fr & Lo & Gap & (E' & R' & _) & L).
pose proof(proj1(proj1(proj1 J)))as(E & R & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Past))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.

pose proof(readable_same bs tx msg fence first x en eq_refl Read)as Ren.
destruct(proj1 Ren ev E)as(cm & target & Msg & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Fen:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame x en tx Fields);intros;reflexivity. }
split.
{ refine(simple_packet_dispatch main sys en u root stack ev rec tail l 71 bs tx msg fence first (or_introl eq_refl)
Here Fetch (path_mapped _ _ _ _ M Site) N _ Call).
intros h z r0 SiteH Eq Run Good.
destruct(bal_inv_frame en en h root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak Eq
(conj N(conj J(conj(conj (proj1(proj1(proj1 J))) L)Ix))))as(_ & (X & R0 & _) & (_ & Lh) & Ih).
assert(Bh:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(Fh:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame en h tx Fen);intros spec I;unfold gas_cell;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory en). }
destruct(proj1(readable_same bs tx msg fence first en h Eq Ren)ev (proj1(proj1(proj1 X))))
as(ch & tgt & PtrH & TgtH & Kh & Ph).
assert(Lh0:w2n ch+40<=scratchStart \/w2n ev+280<=w2n(ch+n2w 32)%w).
{ destruct Ph as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
destruct(resident_self_reads input ctxt s0 k sys h z r0 lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ch tgt
D Sys SiteH U P TimeSys Floor Order N Lh0 PtrH TgtH Fh Kh
(conj Bh(conj(conj X(conj R0(fun _ _=>eq_refl)))(conj Ih(ex_intro _ aa(ex_intro _ ak Lh))))) Run Good)as(By & Jy & _).
exact(conj Jy By). }
split.
{ assert(Reach:reached driver head frame_dispatch_call en).
{ refine(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w G Pos Tick)). }
refine(self_read_site input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Path Reach U P TimeSys Floor Order Fen Ren _ _ Fetch Call).
- exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- exact(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl (conj Ix0 W0)). }
right;intros items Rows.
destruct(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)
as(ws & item & _ & Work & _ & _ & _ & Prefix & _).
exact(proj2(readable_self_dispatch_rows input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first cm target aa ak first (n2w 0) address lo items ws item kb
D Sys Here U P TimeSys Floor Order Before After N Lim Msg Tgt TK Fen Lo J Ix L Work Prefix Rows Fetch Call)).
Qed.
End QcB8.

Module Qb5f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QEO QTN Qs3 QqJ QbAz QzI QbAA QWX QcB8 QrK Qgu QT Qap QaT Qfm Qbf QbF QcY Qaj QaE Qb1 QbA QaR QdF QbO Qai QaN Qer QJ QN QrS QG QaF Qgo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition boundary_writer (codes:list N) (s t:S) j:Prop:=
cleanup_step s t j \/
(~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\~short_stack_at s b /\
(List.In(w2n b)codes \/160<=w2n b<=164 /\log_conflict s)).

Definition boundary_writes (codes:list N):Prop:=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut ->
metered_head x ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->
boundary_writer codes (dec_clock x)y j ->Head y /\banked_buffer_head start y.

Theorem boundary_writes_self input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
transaction_fields_after_record x tx /\readable_launcher bs tx msg fence first x /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_writes after_self_reads ->packet_at_cut start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D Eq main Sys Path U P Time Floor Before After Le Prior Credit Snap Other x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|Rest] & _)]|(NC & pc & b & Pc & Fetch & NE & NS & Bad)].
- apply Step;now left.
- pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Fields & Targets & kb & Layout).
unfold w2w in Fetch;rewrite <-Byte in Fetch.
rewrite Eq in *.
exact(resident_self_packet input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo
D U P Sys Path Time Floor Before After Pr On Run ltac:(lia) Sep Bank W Le Strict Prior Credit Fields Targets Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl Rest))))) ].
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Boundary.
End Qb5f.

Module QcdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QEO Qdp9 QbYb QTN Qs3 QqJ QbAz QzI Qp5 QWX QrK QcdC Qb5f Qgu QT QMy Qap QaT Qfm Qbf QbF QcY Qaj QaE Qb1 QbA QaR QdF QbO Qai QaN Qer QJ QN QrS QG QaF Qaz QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition activation_writer (codes:list N) (s t:S) j:Prop:=
cleanup_step s t j \/
(~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\~short_stack_at s b /\
(List.In(w2n b)codes \/(160<=w2n b<=164 \/w2n b=255) /\log_conflict s)).

Definition activation_writes (codes:list N):Prop:=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut ->
metered_head x ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->
activation_writer codes (dec_clock x)y j ->Head y /\banked_buffer_head start y.

End Boundary.

Theorem boundary_writes_destruct start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo /\
exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
w2n pl+64<=w2n bs ->
activation_writes start head cut bs pl rows n bo arr tx log buf address msg fence first lo after_destruct_reads ->
boundary_writes start head cut bs pl rows n bo arr tx log buf address msg fence first lo after_store_reads.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After L0 FP FB Le Prior Credit Snap PL Other.
intros x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|[Range Conflict]])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)255)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(destruct_partition _ Byte No))))))]. }
destruct(classic(log_conflict (dec_clock x)))as[Bad|Clear].
{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_intror Code)Bad))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx & Targets & Pack & kb & Kpl & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in *.
exact(destruct_packet_iteration input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop
D U P Sys Path Time Floor Nib O BA Low Gap Before After Pr On Run ltac:(lia) Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_introl Range)Conflict))))))].
Qed.
End QcdD.

Module QbSw.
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
Import Qcx QhY QbiN QaTN QGm Q9s Qyb Qhf QaQ Qar Qad.
Open Scope N_scope.
Import ListNotations.

Import QaKJ QaoT QbgN Qdl Qi0 Qam.

Lemma saved_parent_index (p r top:word 64) tail:
List.In (p,r) tail ->exists child,List.In (child,p)(saved_pairs top tail).
Proof.
revert top;induction tail as[|(q,u) rest IH];intros top I;[contradiction|].
destruct I as[E|I].
- injection E as <- <-;exists top;now left.
- destruct(IH u I)as(child & J);exists child;now right.
Qed.

 
Lemma chain_cache_gap (s:state 64 HostMemory.HostMemory) ev rec tail bs pl tx msg fence first ws item:
current_chain s ev rec tail ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
live_cache s ws item ->cache_locations pl bs msg item ->
~parked_cache_overlap s ev msg ->suspended_clear s msg ->
forall p r,List.In (p,r)((ev,rec)::tail) ->apart_from(relocated_segment s p)item.
Proof.
intros C (owned & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & Own) Cache Loc Active Clear p r I.
assert(No:~parked_cache_overlap s p msg).
{ destruct I as[E|J].
- injection E as <- <-;exact Active.
- destruct(saved_parent_index p r rec tail J)as(child & Edge).
intro Bad;apply(Clear child p);[exists ev,rec,tail;auto|now left]. }
intros b len c k Sel Seg.
pose proof(proj2(Own p r I b len Sel))as Above.
destruct(Loc c k Seg)as[(_ & End)|High];[right;lia|].
apply NNPP;intro Bad;apply No;exists ws,item,b,len,c,k;split;[exact Cache|split;[now left|auto]].
Qed.
End QbSw.

Module Qa9X.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QmO QY QwQ QbE Qavd QhB QiZ Qyb Qc6 QZ Qbf QbF Qdl QaK Qb1 QbA QoS QcQ QdF QsZ Qro Qac Qvd QbD Qks Ql7.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition saved_mark (s:S) r:Prop:=
gas_cell s r 16=panSem.Word(n2w 0) \/
w2n(load_table(memory s)r 48)<=w2n(load_table(memory s)r 8).

Definition saved_marks (s:S)(fs:list(word 64*word 64)):Prop:=
forall p r,List.In(p,r)fs -> saved_mark s r.

Lemma nested_record_room root stack fs:
nested_frames root stack fs -> forall p r,List.In(p,r)fs ->w2n r+104<=dimword 64.
Proof.
intros N;induction N;intros p r [Eq|I].
- injection Eq as <- <-;pose proof(w2n_lt ev);lia.
- contradiction.
- injection Eq as <- <-;pose proof(w2n_lt child);lia.
- exact(IHN p r I).
Qed.

Lemma nested_mark_transport (s t:S) ev rec tail root stack:
nested_frames root stack ((ev,rec)::tail) ->observed_equal s t ev rec ->
saved_marks s ((ev,rec)::tail) ->saved_marks t ((ev,rec)::tail).
Proof.
intros N Obs Old p r I.
pose proof(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
assert(Band:record_band ev rec r).
{ destruct I as[Eq|I];[injection Eq as <- <-;now left|].
right;split;[exact(proj1(nested_records_above _ _ _ _ _ N p r I))|].
exact(nested_record_room _ _ _ N p r (or_intror I)). }
assert(K:forall i,i<64 ->i<>32 ->memory t(r+n2w i)%w=memory s(r+n2w i)%w).
{ intros i B D;exact(Obs _(band_observes_link ev rec r i Gap Band B D)). }
unfold saved_mark,gas_cell,load_table;rewrite !K by lia;exact(Old p r I).
Qed.

Lemma saved_mark_bound (s:S) r parent prev kind m:
saved_mark s r ->frame_link s r parent prev kind m ->kind<>n2w 0 ->
w2n(load_table(memory s)r 48)<=w2n prev.
Proof.
intros [Bad|Bound] (_ & V & K & _) NZ.
- rewrite K in Bad;injection Bad as Eq;contradiction.
- change(w2n(load_table(memory s)r 48)<=w2n(theWord(gas_cell s r 8)))in Bound.
rewrite V in Bound;exact Bound.
Qed.
End Qa9X.

Module QaBC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbSw QbAz QWX QbAm QaoT Qyb Qdl Qhf QN Qad.
Import Qa9X.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Fixpoint packets_ordered (s:S)(frames:list(word 64*word 64)):Prop:=
match frames with
| []=>True
| (ev,_)::tail => packets_ordered s tail /\
forall b len,packet_allocations s ev b len ->
forall p r,List.In(p,r)tail ->forall a n,packet_allocations s p a n ->w2n a+n<=w2n b
end.

Definition ordered_head (s:S):Prop:=forall ev rec tail,current_chain s ev rec tail ->
packets_ordered s ((ev,rec)::tail) /\saved_marks s ((ev,rec)::tail).

Lemma ordered_no_conflict s:ordered_head s ->~log_conflict s.
Proof.
intros O (ev & rec & tail & Chain & l & data & cap & p & r & b & len & Slot & D & C & Small & Low & I & Rel & Bad).
apply Bad;right;refine(proj2(proj1(O ev rec tail Chain)) data (8*cap) _ p r I b len (or_introl Rel)).
right;exists l,cap;auto 6.
Qed.

Lemma packets_ordered_back s t frames:
packets_ordered s frames ->
(forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
packets_ordered t frames.
Proof.
induction frames as[|[ev rec] tail IH];[auto|].
intros(Old & Before)Back;split.
- apply IH;[exact Old|intros p r I;exact(Back p r (or_intror I))].
- intros b len A p r I a n B.
exact(Before b len (Back ev rec (or_introl eq_refl) b len A) p r I a n (Back p r (or_intror I) a n B)).
Qed.

Definition packets_below (s:S)(tail:list(word 64*word 64))(hp:word 64):Prop:=
forall p r,List.In(p,r)tail ->forall a n,packet_allocations s p a n ->w2n a+n<=w2n hp.

Lemma parked_below s ev rec tail bs tx msg fence first hp:
current_chain s ev rec tail ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
packets_below s tail hp.
Proof.
intros Chain Target C Ptr p prev I a n Item.
destruct(saved_parent_index p prev rec tail I)as(ch & J).
assert(Edge:parked_edge s ch p)by(exists ev,rec,tail;exact(conj Chain J)).
pose proof(proj2(proj2(proj1(proj1(proj2(proj2 Target)) ch p Edge))))as LogP.
assert(Single:reserved_chain s bs tx msg fence first [(p,prev)]).
{ destruct C as(owns & Rt & All);exists owns;split;[exact Rt|].
intros q r [Eq|Bad];[injection Eq as <- <-;exact(All p prev (or_intror I))|contradiction]. }
pose proof(reserve_active_packet s bs tx msg fence first p prev [] Single LogP)as RX.
destruct RX as(h & _ & _ & _ & Top & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
unfold heap_ptr_at in Ptr,Top;rewrite Ptr in Top;injection Top as <-.
exact(proj2(proj2(Bound a n Item))).
Qed.

Lemma ordered_advance s t ev rec tail hp:
packets_ordered s ((ev,rec)::tail) ->packets_below s tail hp ->
(forall p r,List.In(p,r)tail ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
packets_ordered t ((ev,rec)::tail).
Proof.
intros(Older & Before)Below Back Advance;split;[exact(packets_ordered_back s t tail Older Back)|].
intros b len Alloc p r I a n Other.
specialize(Back p r I a n Other).
destruct(Advance b len Alloc)as[Old|New];[exact(Before b len Old p r I a n Back)|exact(N.le_trans _ _ _ (Below p r I a n Back) New)].
Qed.
End QaBC.

Module QbnX.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QmO QaBC Qavd QhB QiZ Qyb Qc6 QZ Qbf QbF Qdl QaK Qb1 QbA QoS QcQ QdF QsZ Qro Qac Qvd QbD Qks Ql7.
Import Qa9X.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma ordered_push (s t:S) ev rec tail root stack child fresh kind msg:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->ordered_head s ->
active_child t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->
saved_mark t fresh ->kind<>n2w 0 ->frame_link t fresh ev rec kind msg ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len) ->
(forall b len,~packet_allocations t child b len) ->ordered_head t.
Proof.
intros C N (_ & Full & _) Old Et Ct Mark NZ Link Obs Parent Empty e top rest (E & R & Chain).
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t child fresh _ (spill_child t child fresh ev rec kind msg _ NZ Link Sp) _ Chain)as Eq.
injection Eq as <-.
split.
2:{ intros p r [Pair|I].
- injection Pair as <- <-;exact Mark.
- exact(nested_mark_transport s t ev rec tail root stack N Obs (proj2(Old ev rec tail C)) p r I). }
split;[|intros b len A;exfalso;exact(Empty b len A)].
apply(packets_ordered_back s t _ (proj1(Old ev rec tail C))).
intros p r [Pair|I].
- injection Pair as <- <-;exact Parent.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(parked_allocations_high s t ev p r High Fr Above (Full p r I)).
Qed.

Lemma ordered_root head n:reflected_potential 1 head=Some n ->ordered_head (initial_frames head).
Proof.
intros Meter ev top tail (A & B & Ch).
destruct(singleton_meter_structure head n Meter)as(e & r & E & R & Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root(initial_frames head)e r Tag))as Eq.
injection Eq as ->;split.
2:{ intros p q [Pair|I];[injection Pair as <- <-;now left|contradiction]. }
split;[exact I|intros b len A0 p prev []].
Qed.

Definition order_transition head (cut:N) (Valid:S->Prop):Prop:=
forall a b,Qb1.driver_prefix head a ->enters_loop frame_guard a=true ->
evaluate(frame_iteration,dec_clock a)=(None,b) ->enters_loop frame_guard b=true ->
cut<clock b ->Valid a ->Valid b ->ordered_head a ->ordered_head b.

Lemma ordered_history head cut (Valid:S->Prop) n:
reflected_potential 1 head=Some n ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->Valid x) ->
order_transition head cut Valid ->
forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->ordered_head x.
Proof.
intros Meter Prior Step x Trace;induction Trace as[|a b P IH On Iter];intros Next After.
- exact(ordered_root head n Meter).
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock b<=clock a-1)in Le.
exact(Step a b P On Iter Next After (Prior a P On ltac:(lia))
(Prior b (Qb1.prefix_next head a b P On Iter) Next After)(IH On ltac:(lia))).
Qed.

Lemma ordered_frame (s t:S):state_frame t=state_frame s ->ordered_head s ->ordered_head t.
Proof.
intros Frame Old ev rec tail (E & R & Ch).
assert(C:current_chain s ev rec tail).
{ rewrite(f_equal (@globals 64 _) Frame:globals t=globals s)in E,R.
exact(conj E(conj R(spill_chain_memory t s ev rec _ (eq_sym (f_equal (@memory 64 _)Frame)) Ch))). }
split.
2:{ unfold saved_marks,saved_mark,QY.gas_cell;rewrite(f_equal (@memory 64 _)Frame:memory t=memory s);exact(proj2(Old ev rec tail C)). }
apply(packets_ordered_back s t _ (proj1(Old ev rec tail C))).
intros p r I b len.
change(packet_allocations (state_frame t) p b len ->packet_allocations (state_frame s) p b len).
now rewrite Frame.
Qed.
End QbnX.

Module QbSx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmO QGL QaBC Qavd QWX QhB QiZ Qyb QZ Qih Qdl QaK QcQ QbO Qro Qct Qhf QN QbD Qks Qad Ql7.
Import Qa9X.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

 
Lemma ordered_survivor (s t:S) ev rec tail root stack hp:
spill_chain s ev rec ((ev,rec)::tail) ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->(packets_ordered s ((ev,rec)::tail) /\saved_marks s ((ev,rec)::tail)) ->packets_below s tail hp ->
startup_stack t ev rec ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
ordered_head t.
Proof.
intros C N Full Old Below (Et & Ct & _) Obs Advance e top rest (E & R & Chain).
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ C
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
split;[|exact(nested_mark_transport s t ev rec tail root stack N Obs (proj2 Old))].
refine(ordered_advance s t ev rec tail hp (proj1 Old) Below _ Advance).
intros p r I.
destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(parked_allocations_high s t ev p r High Fr Above (Full p r I)).
Qed.

Lemma ordered_local (s t:S) ev rec tail root stack bs tx msg fence first hp:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
startup_stack t ev rec ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
ordered_head t.
Proof.
intros C N (_ & Full & _) Old Read Chain H.
exact(ordered_survivor s t ev rec tail root stack hp (proj2(proj2 C)) N Full (Old ev rec tail C)
(parked_below s ev rec tail bs tx msg fence first hp C Read Chain H)).
Qed.

Lemma ordered_pop (s t:S) child top ev rec tail root stack bs tx msg fence first hp:
current_chain s child top ((ev,rec)::tail) ->
nested_frames root stack ((child,top)::(ev,rec)::tail) ->
packet_state s child top ((ev,rec)::tail) ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((child,top)::(ev,rec)::tail) ->heap_ptr_at s hp ->
startup_stack t ev rec ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
ordered_head t.
Proof.
intros C Nested (_ & Full & _) Old Read Chain H.
pose proof(parked_below s child top ((ev,rec)::tail) bs tx msg fence first hp C Read Chain H)as Bound.
destruct(Old child top ((ev,rec)::tail) C)as((PrevOrd & _) & Marks).
assert(Order:packets_ordered s ((ev,rec)::tail) /\saved_marks s ((ev,rec)::tail)).
{ split;[exact PrevOrd|intros p r I;exact(Marks p r (or_intror I))]. }
pose proof(proj2(proj2 C))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(Prev:spill_chain s ev rec ((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest & Eq);injection Eq as <- <- <-;exact Sub. }
refine(ordered_survivor s t ev rec tail root stack0 hp Prev N _ Order _).
- intros p r I;exact(Full p r (or_intror I)).
- intros p r I;exact(Bound p r (or_intror I)).
Qed.
End QbSx.

Module QcB9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QbAc QaB0 QTN Qbtc QMj QbnX QbSx QaBC QzI QbId QbwE QbDW QWX QXT QI1 QY QiD Qh3 Qiy QaT QZ Qfm Qbf QcY Qih Qdl QaK Qeq QaE Qb1 QQ QcQ QbO Qpg Qab QsZ QaN Qer QwJ Q97 QFz Qlp Qhf Qi0 QN Q2u QrS QaF.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import ListNotations.
Section Bank.
Local Abbreviation F:=HostMemory.HostMemory.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma ordered_bank_dispatch (s t:state 64 F)ev rec tail root stack l (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
extended_bank_byte(w2n op)=true ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
evaluate(frame_dispatch_call,s)=(None,t) ->Good s ->current_chain s ev rec tail ->
readable_launcher bs tx msg fence first s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
ordered_head s ->ordered_head t.
Proof.
intros Before After Check Fetch M N X Run Head Chain Read Res Old.
pose proof(proj1 X)as Exec.
pose proof(proj1(proj1 Exec))as Ev.
pose proof(proj2(proj1 Head) ev Ev)as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(logFields_refl s ev))Run)as(_ & _ & _ & Logs).
destruct(xinv_extended_bank_byteQ(relocated_segment s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(fun b len R=>R))Run)as(_ & Del).
destruct(extended_bank_byte_frame s t ev rec hp (w2n op) Check Fetch M Fr Low Gap H Max Exec Run)as(End & Obs).
refine(ordered_local s t ev rec tail root stack bs tx msg fence first hp Chain N
(proj1(proj2 X)) Old Read Res H (proj1 End) Obs _).
intros b len Item;left;destruct Item as[S|(header & cap & Slot & Data & Size & Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P & R & C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.

Lemma ordered_short_dispatch (en out:state 64 F)root stack ev rec tail l (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(early_dispatch_exit en op \/short_stack_at en op) ->
eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped en ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l en ->
evaluate(frame_dispatch_call,en)=(None,out) ->Good en ->current_chain en ev rec tail ->
readable_launcher bs tx msg fence first en ->reserved_chain en bs tx msg fence first ((ev,rec)::tail) ->
ordered_head en ->ordered_head out.
Proof.
intros Before After Short Fetch M N Live Call Head Chain Read Res Old.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof Ps as(Act & Tl & _).
pose proof(executing_stack_floor en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
pose proof(proj2(proj1 Head) ev Ev)as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & Hp & Al & Hi & _) & _) & _).
change(w2n hp<=scratchStart)in Hi.
destruct(short_keeps_headers en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J & Cells).
assert(Foot:(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\
forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(early_exit_frame_catalog en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(short_stack_frame_catalog en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys & W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->gas_cell out ev i=gas_cell en ev i).
{ intros i I;destruct(operand_header ev rec i Fe Gap I);now apply Cells. }
assert(Bank:bank_words en out ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(early_bank en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold active_child in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as <-.
exact(short_operand_dispatch_bank en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo & Obs).
assert(Own:forall a,owned_packet_cell en ev a ->memory out a=memory en a).
{ intros a A;destruct(active_cell_shape_hp en ev rec hp a(full_pair en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(anc_active_cell ev rec a Fe Low Gap X)as(_ & Hd & _).
destruct X as[(_ & Lt & _)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite frame_slot_offset in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
refine(ordered_local en out ev rec tail root stack bs tx msg fence first hp Chain N
Ps Old Read Res Hp (proj1 Wo) Obs _).
intros b len A;left;exact(active_packet_back en out ev rec Act Own b len A).
Qed.

Lemma ordered_pending (start head x y:state 64 F) j:
mapped head ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Qb1.driver_prefix head x ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
readable_launcher bs tx msg fence first x ->Good x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
ordered_head x ->~ordered_head y ->Qbtc.log_pending (dec_clock x)y j.
Proof.
intros M Before After P Past Read Logs Run W Old Bad.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Past)as Sep.

destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & R) & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
assert(Mx:mapped(dec_clock x))by exact(path_mapped _ _ _ _ M(buffer_prefix_reached head x P)).
destruct(frame_iteration_split _ _ _ (proj1 Mx)Run W)as[Finish|(pc & u & b & w & Pc & Fetch & Call & Grade & End & Cost)];[now left|].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as Hen.
pose proof(readable_same bs tx msg fence first x en eq_refl Read)as Ren.
pose proof(ordered_frame x en eq_refl Old)as Oen.
pose proof(R ev rec tail(conj Ev(conj Cur Spill)))as Rt.
destruct(extended_bank_byte(w2n b))eqn:Check.
{ exfalso;apply Bad;apply(ordered_frame u y End).
exact(ordered_bank_dispatch
(frame_call_state(before_selection(dec_clock x))pc) u ev rec tail root stack l b Before After Check Fetch Mx Nest Xs Call Hen (conj Ev(conj Cur (spill_chain_memory (dec_clock x) en _ _ _ eq_refl Spill))) Ren (reserved_chain_mg (dec_clock x) en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt) Oen). }
destruct(classic(cleanup_step(dec_clock x)y j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
exists pc,b;split;[exact Pc|split;[exact Fetch|split]].
{ apply in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;pose proof(w2n_lt b);change(dimword 8)with 256 in *;lia|].
now rewrite N2Nat.id,Check. }
assert(No:~(early_dispatch_exit en b \/short_stack_at en b)).
{ intro Short;apply Bad;apply(ordered_frame u y End).
exact(ordered_short_dispatch en u root stack ev rec tail l b Before After Short Fetch Mx Nest Xs Call Hen (conj Ev(conj Cur (spill_chain_memory (dec_clock x) en _ _ _ eq_refl Spill))) Ren (reserved_chain_mg (dec_clock x) en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt) Oen). }
change(~early_dispatch_exit en b /\~short_stack_at en b);tauto.
Qed.
End Bank.
End QcB9.

Module Qb5g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcdD QTN Qbtc QqJ QcB9 QbnX QaBC QzI QWX Qgu QaT Qfm Qbf QbF QcY Qaj QaE Qb1 QbA QQ QdF QbO QaN Qer Qvd QN QrS QaF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition switch_writer (codes:list N) (s t:S) j:Prop:=
cleanup_step s t j \/
(~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\~short_stack_at s b /\
List.In(w2n b)codes).









End Boundary.
End Qb5g.

Module Qdqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qpu QcT2 QcU1 QcT3 Qbe6 QcA5 QcA6 QbID QaoS QaB0 QTN QbnX QbSx QasX QaBC QzI QWX Qbla Qbe5 Qagn QrK Q1g QLQ Qgu Qas QT Qh3 Qap QaT Qbf QcY QaK Qak Qtm QaE Qp9 QqL QQ QbO Qab Qai QJ Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_destruct_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->ordered_head s ->ordered_head t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved Old.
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
assert(B:bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s)
by exact(conj N(conj J(conj(conj St L)Ix))).
destruct(destruct_dispatch_meter input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch B (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as((Et & Ct & _) & _ & Obs).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & Tables & _ & Links) & _).
pose proof Stt as(Epost & Cpost & _).
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
refine(ordered_local s t ev rec tail root stack bs tx msg fence first hp (conj Ev(conj Cur Spill)) N
(proj1(proj2 X)) Old Saved C Hp Stt Obs _).
enough(H:destruct_headers s t bs tx msg fence first ev hp).
{ destruct H as(Del & Vector).
intros base len [D0|(q & c0 & S0 & Data & Size & Small & Heap & Len)].
- destruct(Del base len D0);[left;now left|now right].
- destruct(Vector q base c0 S0 Data Size Small)as[(A & V & Z)|(Above & _)];[left;right;exists q,c0;auto 8|now right]. }
pose proof(proj1(proj2 X))as(Packet & _).
pose proof(proj2(proj2(proj2 X)))as Slot.
refine(header_post_result s ev l hp bs tx msg fence first t Slot _).
refine(header_dispatch s ev rec l hp bs tx msg fence first main sys t lower
Ms (proj1 Live) Site Fetch Fr Gap (executing_stack_floor s ev rec Live) Slot Packet Time _ Call).
intros h site f args x body ls rt v z Hit Eq Name At Here Pre En Run Bound.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
change(List.In f (List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(destruct_prefix_headers input ctxt s0 k main sys hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak lower
D Root U P Ms Site Fetch B (Loc ev Ev) Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq Prefix At Here En Run Bound Pre).
- exact(destruct_emit_headers input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Good Root U P Before After Ms Site Fetch B (Loc ev Ev) Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
- exact(destruct_deletion_headers input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Orders Marks Layout Good Root U P Before After Ms Site Fetch B (Loc ev Ev) Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
Qed.
Theorem ordered_after_destruct input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->readable_launcher bs tx msg fence first s ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_log_left s op) ->saved_pending s t j (fun _ op=>saved_destruct_left s op).
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Edge Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
apply Bad;apply(ordered_frame u t End).
refine(ordered_destruct_dispatch input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After
(orders_memory msg tx s en eq_refl Orders)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good)
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (readable_same bs tx msg fence first s en eq_refl Ready) (ordered_frame x en eq_refl Edge)).
Qed.
End Qdqa.

Module QbYc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QsE QaP3 QaA9 Qb4G QbSx QaBC QsA QWX QFZ QiD Qiy QaT Qdl QLw Qqn QQ QcQ QbO Qpg Qro QJ Qhf QN QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma ordered_frozen (s t:S) ev rec tail root stack bs tx msg fence first hp:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
bank_words s t ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
ordered_head t.
Proof.
intros C N Pack Old Read Res H (Exec & Obs) Cells.
refine(ordered_local s t ev rec tail root stack bs tx msg fence first hp C N
Pack Old Read Res H (proj1 Exec) Obs _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
intros b len A;left;exact(packet_headers_preserved s t ev rec Fr (proj1 Pack) Cells b len A).
Qed.

Lemma ordered_jump_load input ctxt s0 k (s t:S) ev rec tail root stack bs tx msg fence first hp l (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0) frame_dispatch_call s ->
(w2n op=53 \/w2n op=86 \/w2n op=87) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
evaluate(frame_dispatch_call,s)=(None,t) ->ordered_head t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X)) Old Read Res H _ _).
all:change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;
assert(Test:w2n op=53 \/exists c,w2n op=jump_byte c)by
(destruct Cases as[Num|[Num|Num]];[now left|right;exists false;exact Num|right;exists true;exact Num]);
destruct Test as[Code|(c & Code)];rewrite Code in Fetch.
- exact(calldata_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap (proj1 X) Call).
- exact(jump_frame_banks c s t ev rec Fetch M Fr Gap (proj1 X) Call).
- intros a A _;exact(calldata_owned input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call a A).
- intros a A _;exact(jump_owned c s t root stack ev rec tail l Fetch M N X Call a A).
Qed.

Lemma ordered_arithmetic input ctxt s0 k (s t:S) ev rec tail root stack bs tx msg fence first hp l (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0) frame_dispatch_call s ->
read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
evaluate(frame_dispatch_call,s)=(None,t) ->ordered_head t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X)) Old Read Res H _ _).
- exact(arithmetic_frame_banks input ctxt s0 k s t ev rec _ D Site (proj2(log_arith_checks op Cases)) Fetch M Fr Gap (proj1 X) Call).
- intros a A _;destruct(log_arith_checks op Cases)as(Check & Price).
exact(arith_owned input ctxt s0 k s t root stack ev rec tail l _ bs tx msg fence first D Site Check Price Fetch M N X Res Call a A).
Qed.
End QbYc.

Module Qdqb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qb4i QbiS Q1J Qb4g QbbB QqJ QbYc QbnX QasX QaBC QzI Qamj QWX QbgL Qagn Qgu Qas QI1 QT Qap QaT QZ Qbf QcY Qih QaK Qtm QaE Qp9 QqL QbO Qai QJ Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_account_dispatch input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
((op=49 \/op=63 \/op=59) \/ (op=60 /\copy_ready s)) ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
readable_launcher bs tx msg fence first s ->ordered_head s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
ordered_head t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Read Old Fetch Call.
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
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp
(conj Ev(conj Cur Spill)) N (proj1(proj2 X)) Old Read C Hp _ _).
- destruct Kind as[Kind|(-> & Copy)].
+ destruct(account_dispatch_packet input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt & _ & Obs) & _) & _).
exact(conj (proj1 Xt) Obs).
+ destruct(extcopy_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt & _ & Obs) & _) & _).
exact(conj (proj1 Xt) Obs).
- intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
destruct Kind as[Kind|(-> & Copy)].
{ exact(account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x
D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call). }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(extcopy_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x
D Copy Buf Root Site U P Time Floor Order N Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Fetch Call Before KeyGap After
(conj Cls(conj Unt(conj Rx Skip))) Hand Cell)).
Qed.

Theorem ordered_after_accounts input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
readable_launcher bs tx msg fence first x ->
metered_head x ->ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ b=>log_writer_filter s b) ->saved_pending s t j (fun _ b=>saved_extcopy_left s b).
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Read Fuel Old Bad Pending.
destruct Pending as[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj (conj Other _) _)))))).
all: intro Kind;apply Bad;apply(ordered_frame u t End);
refine(ordered_account_dispatch input ctxt s0 k sys en u (w2n op) lower bs pl rows n bo arr tx log buf address msg fence first lo
D _ Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After Key
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start x en eq_refl (N.le_sub_l _ _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
(readable_same _ _ _ _ _ x en eq_refl Read) (ordered_frame x en eq_refl Old) Fetch Call).
- now left.
- right;exact(conj Kind(proj1(meter_ranges x en Fuel eq_refl))).
Qed.
End Qdqb.

Module QcdE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlA QFM QKV Q7v QbYc QbnX QasX QaBC QzI Qamj QWX QaXR QbgM Qbk8 Qagn QbiV QbkX Qbql QrK Q1g Qgu Qas QI1 QT QfD QiD Qap QaT QZ Qbf QcY Qih QaK Qtm QaE Qp9 Qlo QqL Qai QJ Qac Qaa QN QG Qgo.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma ordered_exclude (x t:S) j (R:S->word 8->Prop)(test:N->Prop):
let s:=dec_clock x in
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>R s op) ->
(forall en u op,state_frame en=state_frame s ->clock en<=clock s ->reached frame_iteration s frame_dispatch_call en ->
R s op ->test(w2n op) ->eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->ordered_head en ->ordered_head u) ->
saved_pending s t j (fun en op=>R s op /\~test(w2n op)).
Proof.
intros s Old Bad [Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)] Step;[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(ordered_frame u t End).
exact(Step en u op eq_refl (N.le_refl _) Site Other Test Fetch Call (ordered_frame x en eq_refl Old)).
Qed.

Theorem ordered_self input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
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
readable_launcher bs tx msg fence first s ->ordered_head s ->ordered_head t.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & LiveRows)
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & _) Fetch Call Saved Old.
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
assert(W:forall a,(saved_copy_clear ev rec a \/copy_clear ev rec a) ->handler_outside ev rec a ->
cellP s ev rec a(memory s a) ->
call_records s t tx msg /\bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+ refine(proj2(proj1(selfbalance_dispatch_records input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _ (or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+ exact(saved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(reserved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(Cls0 & Hand0 & Unt0 & Rx0 & Cell0).
assert(Clear0:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _ (or_intror Clear0) Hand0 Cell0)as(_ & Bank & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp (conj Ev(conj Cur Spill)) N
(proj1(proj2 X)) Old Saved C Hp Bank _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(proj2(W x (or_intror(conj Cls(conj Unt(conj Rx Skip)))) Hand Cell)))).
Qed.

Theorem ordered_after_self input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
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
readable_launcher bs tx msg fence first x ->ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_tstore_left s op) ->saved_pending s t j (fun _ op=>saved_self_left s op).
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Edge Bad Pending.
refine(ordered_exclude x t j saved_tstore_left (fun v=>v=71) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(ordered_self input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor _ Before After
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read) Old).
change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
Qed.
End QcdE.

Module Qdqc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QaqY QaB0 QaIP QbRU QTN QqJ QcdE QbSx QasX QaBC QzI QWX Qbe5 Qagn QbR6 Qgu Qkp QdR Qbf QaK Qcq QaE QQ QcQ QbO Qab QJ Qac Qaa QN QG Qay.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_after_log (start x t:S) bs pl rows n bo arr tx log buf address msg fence first lo j:
let s:=dec_clock x in
mapped start ->reached QG.entry_call start frame_iteration s ->
guest_arenas x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
readable_launcher bs tx msg fence first x ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_sstore_left s op) ->saved_pending s t j (fun _ op=>saved_log_left s op).
Proof.
intros s M At Ax Good Read Before After Sep Bank Fuel Edge Bad Pending.
refine(ordered_exclude x t j saved_sstore_left (fun v=>160<=v<=164) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
assert(Arena:guest_arenas en)by(change(guest_arenas(state_frame en));rewrite Eq;exact Ax).
pose proof(proj1(meter_ranges x en Fuel Eq))as Copy.
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(selected_buffer start x en Eq Le Bank)as Bn.
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)
as(((B & Xs) & Res) & (P & Rt & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Buf:placed_frame_buffer en ev).
{ destruct Bn as(e & rr & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold active_child in E,Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
destruct(copy_cells en ev Buf Arena (Copy ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(load_cell_word en ev 16)as H16.
pose proof(ex_intro _ _ (conj H32 Align):len_aligned en ev)as Al.
destruct(log_meter_dispatch start en u root stack ev rec tail l (w2n op) _ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St & Obs) & _).
destruct Rt as(hp & _ & _ & _ & H & _ & Max & _).
pose proof(conj Ev(conj Cur Spill))as Chain.
pose proof(Res ev rec tail Chain)as C.
pose proof(active_log_range start en u root stack ev rec tail l (w2n op) _ _ bs tx msg fence first hp C H Max
(proj1(proj1 Head) ev Ev) M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as Origin.
exact(ordered_local en u ev rec tail root stack bs tx msg fence first hp Chain N
(proj1(proj2 X)) Old (readable_same _ _ _ _ _ x en Eq Read) C H (proj1 St) Obs
(log_packet_origin en u ev rec l hp (proj2(proj2(proj2 X))) Origin)).
Qed.
End Qdqc.

Module Qdqd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QMt QsE QcTJ Qb4h QbD9 QbYc QaBC QWX QiD Qiy QaT Qdl QQ QcQ QbO QJ Qhf QN QG Qad QLD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma ordered_lookup input ctxt s0 k (s t:S) ev rec tail root stack bs tx msg fence first hp l (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0) frame_dispatch_call s ->
(w2n op=64 \/w2n op=92) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
evaluate(frame_dispatch_call,s)=(None,t) ->ordered_head t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X)) Old Read Res H _ _).
all:unfold w2w in Fetch;destruct Cases as[Eq|Eq];rewrite Eq in Fetch.
- exact(arithmetic_frame_banks input ctxt s0 k s t ev rec (n2w 64) D Site ltac:(vm_compute;reflexivity) Fetch M Fr Gap (proj1 X) Call).
- exact(tload_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap (proj1 X) Call).
- intros a A _.
exact(anc_log_owned input ctxt s0 k s t root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked ltac:(vm_compute;reflexivity) Fetch M N X Res Call a A).
- intros a A _.
exact(tload_log_owned input ctxt s0 k s t root stack ev rec tail l bs tx msg fence first D Site Fetch M N X Res Call a A).
Qed.

Lemma ordered_memory (s t:S) ev rec tail root stack bs tx msg fence first hp l op:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
w2n hp<=scratchStart ->bank_words s t ev rec ->memory_actions s t ev rec op ->ordered_head t.
Proof.
intros C N X Old Read Res H Max Bank (_ & _ & _ & Low & Cells).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X)) Old Read Res H Bank _).
intros a A _;exact(packet_cells_preserved s t root stack ev rec tail l hp N X H Cells
(fun x _ B=>Low x ltac:(lia)) a A).
Qed.
End Qdqd.

Module Qdqe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbqm QccJ QbD9 QTN Qbtc QbYc QbnX Qdqd QaBC QzI QWX Qagn Qgu Qh3 Qiy Qbf QcY Qdl QaK QQ QMC QcQ QbO QqO QqX QsZ QaN QFz QrD QJ QN QG QaF Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem ordered_basic input ctxt s0 k (x y:S) j bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped x ->reached QG.entry_call start frame_iteration (dec_clock x) ->
guest_arenas x ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
ordered_head x ->~ordered_head y ->Qbtc.log_pending (dec_clock x)y j ->
saved_pending (dec_clock x)y j (fun _ b=>after_memory_filter (dec_clock x)b).
Proof.
intros D start M Iter Arena Sep Bank Read Logs Step W Old Bad [Clean|(NC & pc & b & Pc & Fetch & Other)].
{ now left. }
pose proof(reached_iteration_dispatch _ _ (dec_clock x) y j pc(proj1 M)Iter Step W NC Pc)as Site.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep)as Tick.
destruct Tick as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(frame_iteration_split(dec_clock x)y j(proj1 M)Step W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
right;exists pc,b,u;refine(conj Pc(conj Fetch(conj _ (conj Call(conj End _))))).
{ exact(reached_iteration_dispatch _ _ (dec_clock x) y j pc(proj1 M)(reached_root _ _) Step W NC Pc). }
assert(Fail:~ordered_head u)by(intro Yes;exact(Bad(ordered_frame u y End Yes))).
pose proof(xinv_data(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xe.
pose proof(reserved_chain_mg(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (CR ev rec tail(conj Ev(conj Cur Spill))))as Res.
pose proof(readable_same bs tx msg fence first x en eq_refl Read)as Re.
pose proof(ordered_frame x en eq_refl Old)as Oe.
assert(C:current_chain en ev rec tail)by exact(conj Ev(conj Cur(spill_chain_memory(dec_clock x) en _ _ _ eq_refl Spill))).
pose proof(proj2(proj1 Logs) ev Ev)as(_ & (_ & _ & _ & _ & _ & _ & (hp & old & fresh & warm & Hp & _ & Max & _) & _) & _).
assert(LoadOk:after_load_filter (dec_clock x)b).
{ destruct Other as(I & E & Sht);refine(conj I(conj E(conj Sht _))).
assert(No:~(w2n b=53 \/w2n b=86 \/w2n b=87)).
{ intro Cases;apply Fail;exact(ordered_jump_load input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call). }
clear - No;tauto. }
assert(Ar:after_arith_filter (dec_clock x)b).
{ split;[exact LoadOk|intro Cases;apply Fail;exact(ordered_arithmetic input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
assert(Look:after_lookup_filter (dec_clock x)b).
{ split;[exact Ar|intro Cases;apply Fail;exact(ordered_lookup input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
apply NNPP;intro Miss;apply Fail.
destruct Bank as(e & r & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;change(active_child x ev)in Ev;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
pose proof(executing_stack_floor en ev rec(proj1 Xe))as Low.
refine(ordered_memory en u ev rec tail root stack bs tx msg fence first hp l (w2w b) C Nest Xe Oe Re Res Hp Max _
(basic_memory_actions input ctxt s0 k D x pc u ev rec b Site Fetch M Fr Low Gap (proj1 Xe) Buf Arena Call Look Miss)).
assert(Kind:w2n b=81 \/exists rev,w2n b=output_byte rev)by(apply NNPP;intro No;exact(Miss(conj Look No))).
unfold w2w in Fetch;destruct Kind as[Hit|(rev & Hit)];rewrite Hit in Fetch.
- exact(mload_dispatch_bank en u ev rec Fetch M Fr Gap (proj1 Xe) Buf Arena Call).
- exact(output_dispatch_bank input ctxt s0 k en u rev ev rec D Site Fetch M Fr Gap (proj1 Xe) Buf Arena Call).
Qed.
End Qdqe.

Module Qdqf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb4h QbbB Qcz9 QTN Qbtc Qr8 QqJ Qdqe QbYc QbnX QaBC QzI QWX Qbde Qagn Qgu Qav Qh3 Qiy Qap QaT Qbf QcY Qih Qdl QaK Qak QFr QQ QcQ QbO QsZ QaN QFz QJ Qi0 Qaa QN Qam QG QaF Qay.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_range input ctxt s0 k (x t:S) j bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
metered_head x ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->mapped x ->reached QG.entry_call start frame_iteration (dec_clock x) ->
guest_arenas x ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(frame_iteration,dec_clock x)=(None,t) ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
ordered_head x ->~ordered_head t ->Qbtc.log_pending (dec_clock x)t j ->
saved_pending (dec_clock x)t j (fun _ b=>log_writer_filter (dec_clock x)b).
Proof.
intros D start Meter Sponge PL Mx At Arena Sep Bank Read Logs Step W Old Lost Pending.
pose proof(ordered_basic input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo D Mx At Arena Sep Bank Read Logs Step W Old Lost Pending)as Mid.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Pre & _).
destruct Mid as[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(read_memory_code en (w2n op)))as[Test|No].
2:{ destruct(memory_partition en (w2n op) No (log_read_case _ _ Other))as[In|(_ & Fail)];[exact In|].
exfalso;exact(proj2(proj2(meter_ranges x en Meter eq_refl)) _ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(xinv_data x en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xen.
pose proof(reserved_chain_mg x en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (CR ev rec tail(conj Ev(conj Cur Spill))))as Cen.
pose proof(readable_same bs tx msg fence first x en eq_refl Read)as Re.
pose proof(ordered_frame x en eq_refl Old)as Oe.
assert(C:current_chain en ev rec tail)by exact(conj Ev(conj Cur(spill_chain_memory x en _ _ _ eq_refl Spill))).
destruct Bank as(e & r0 & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_ & (hp & old & fresh & warm & Ptr & _ & Max & BT & TF & FM & _) & _).
pose proof(keccak_ready_at_dispatch start en M (declaration_base guestAst _ s0 D) Hit)as KR.
destruct(memory_read_interval input ctxt s0 k en u (w2n op) ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap Ptr Max Call)
as(_ & Keys & Keep).
destruct(saved_range_cells input ctxt s0 k en u (w2n op) ev rec D Hit Test (proj2 Other) KR Mx Arena Live Buf Fetch Fr Low Gap Call)
as(Bank & _).
destruct(log_range_cells input ctxt s0 k en u (w2n op) ev rec D Hit Test (proj2 Other) KR Mx Arena Live Buf Fetch Fr Low Gap Call)as(_ & Cells).
apply Lost;apply(ordered_frame u t End).
refine(ordered_frozen en u ev rec tail root stack bs tx msg fence first hp C Nest (proj1(proj2 Xen)) Oe Re Cen Ptr Bank _).
pose proof(proj1(proj1(proj2 Xen)))as Full.
intros z Z _;refine(packet_cells_preserved en u root stack ev rec tail l hp Nest Xen Ptr Cells _ z Z).
intros a A Fit.
destruct(packet_heap_reserved en ev rec hp a (full_pair en ev rec Full) Fr Ptr A Fit)as(base & len & R & Cw).
destruct Cen as(owns & _ & Res).
pose proof(proj2(Res ev rec (or_introl eq_refl) base len R)).
unfold contained_word in Cw;apply Keep;lia.
Qed.
End Qdqf.

Module Qdqg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QqJ QQg QbYc QcdE QasX QaBC QzI Qamj QWX QbgM Qagn QbR5 QMv QbAb QbnH QrK Q1g Qgu Qas QT QMy QdR Qbf QaK QaE Qp9 QQ Qai QJ Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem ordered_after_sload input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_self_left s op) ->saved_pending s t j (fun _ op=>saved_sload_left s op).
Proof.
intros s D start builder main M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad Pending.
refine(ordered_exclude x t j saved_self_left (fun v=>v=84) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)as(((H & Xs) & Chain) & _).
destruct(joint_frame bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as(_ & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
pose proof(proj1(meter_ranges x en Fuel Eq))as Copy.
pose proof(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)as Len.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Here.
destruct H as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack en ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word en ev 32)A). }
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
rewrite <-(f_equal globals Eq:globals en=globals s)in Key.
pose proof(layout_head_cache start en bs pl rows n bo arr tx log buf address msg fence first lo kb Key Len)as CacheHead.
refine(ordered_frozen en u ev rec tail root stack bs tx msg fence first hp (conj Ev(conj Cur Spill)) N
(proj1(proj2 X)) Old (readable_same _ _ _ _ _ x en Eq Ready) (Chain ev rec tail(conj Ev(conj Cur Spill))) Hp
(proj1(initialized_sload_dispatch input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call)) _).
intros z Own High.
destruct(packet_scratch_shape en root stack ev rec tail l hp N X Hp Hi z Own High)as(Cls & Hand & Unt & Rx & Watch).
exact(initialized_sload_cell input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower z
D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch).
Qed.
End Qdqg.

Module Qdqh.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiz Qah QU Qax Qcm QaT QiP QcO Qkn QcPD QaN QN Qj0 QaF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma store_cursor {F}(s t:state 64 F):
code s=guest_table ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
ordered_record_globals(globals s) ->ordered_record_globals(globals t).
Proof.
intros C Fetch Run Order.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
set(en:=dispatch_entry s(n2w 85)).
assert(Op:has_word en(strlit "op")(w2w(n2w 85:word 8):word 64)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
pose proof(fun z r=>ordinary_dispatch_cursor en z (n2w 85) r C Op eq_refl Order)as Cursor.
destruct(frame_call_execution s t _ k C Fetch Run W)as(z & j & J & [(rv & Body & -> & _)|(exn & h & Body & Error & _)]).
- exact(Cursor z _ Body I).
- destruct(Cursor z _ Body I)as(rec & Cur & Ord).
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in *.
assert(Cz:code caught=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
assert(Checks:excludes_site sp_unsafe neutral frame_error_call=true /\check_live false frame_error_call=true /\directly_safe frame_error_call)
by(vm_compute;repeat split;reflexivity).
destruct Checks as(Ex & Live & Safe).
exists rec;split.
+ rewrite(run_keeps_key _ _ (proj2 active_writer_table)(frame_error_call,caught) Cz eq_refl _ _ Error);exact Cur.
+ exact(cap_run frame_error_call caught t(w2n rec) None Cz Ex Live Safe Ord Error I).
Qed.
End Qdqh.

Module QcVs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaG6 Qdqh QY QfD QhB QaT QZ QYI Qaq QaK Qcq Qlo QbO Qkn Qct QbE QN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Definition store_observer {F}(s t:state 64 F) ev rec:=
forall a,sstore_word ev a ->scratchStart<=w2n a ->w2n rec<=w2n a ->
handler_outside ev rec a ->memory t a=memory s a.

Theorem store_placement {F}(s t:state 64 F) ev rec l:
code s=guest_table ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
frame_record ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->placed_frame_buffer s ev ->
startup_stack t ev rec ->store_observer s t ev rec ->
(forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->fp_floor(w2n fp)(globals t)) ->
observed_equal s t ev rec /\placeP t ev rec l /\placed_frame_buffer t ev.
Proof.
intros C Fetch Run Fr Gap ((St & Bank & Record) & Pl & Log) Buf Stack Watch Mono.
pose proof St as(E & R & _ & b & sp & cap & fp & top & B & _ & K & _ & _ & _ & _ & T & Fp & _ & Ord & _).
destruct Bank as(base & size & ptr & B0 & K0 & T0 & Top & Apart).
rewrite T in T0;injection T0 as <-;rewrite B in B0;injection B0 as <-;rewrite K in K0;injection K0 as <-.
assert(Order:ordered_record_globals(globals s))by(exists rec;split;[exact R|exists fp,top;auto]).
destruct(store_cursor s t C Fetch Run Order)as(r & Cr & f & p & Fp' & Ptr & _ & Limit).
pose proof Stack as(Et & Rt & _);rewrite Rt in Cr;injection Cr as <-.
destruct Record as(e & r & A & Cur & _ & Low & _ & Saved).
unfold active_child in E,A;rewrite E in A;injection A as <-;rewrite R in Cur;injection Cur as <-.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Obs:observed_equal s t ev rec).
{ intros a (H & D).
assert(Band:w2n rec<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct H as[(i & I & ->)|Large];[rewrite frame_slot_offset by lia|];lia. }
apply Watch;[|lia|lia|split;[|exact D]];intros i I Eq;subst a;cbn[List.In]in I;
rewrite frame_slot_offset in Band by lia;lia. }
assert(Keep:forall i,List.In i [8;24;32;40;88;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;cbn[List.In]in I;unfold gas_cell.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply frame_slot_offset;lia).
apply Watch;[|lia|lia|split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia]];
intros j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !frame_slot_offset in Eq by lia;lia. }
split;[exact Obs|split].
- split.
+ split;[exact Stack|split].
* exists b,cap,p;rewrite !Keep by(cbn;auto 8);auto 8.
* exists ev,rec;split;[exact Et|split;[exact Rt|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Link:forall i,i<64 ->i<>32 ->memory t(rec+n2w i)%w=memory s(rec+n2w i)%w).
{ intros i I Ne;apply Obs;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia]. }
unfold gas_cell,load_table in *;rewrite !Link by lia;exact Saved.
+ split;[intros u v D H;rewrite Keep in D,H by(cbn;auto 8);exact(Pl u v D H)|rewrite Keep by(cbn;auto 8);exact Log].
- destruct Buf as(w & Fw & Rest);destruct(Mono w Fw)as(w' & Fw' & Le).
exists w';split;[exact Fw'|].
unfold gas_cell in Keep;unfold load_table in *;rewrite !Keep by(cbn;auto 8);lia.
Qed.
End QcVs.

Module Qdqi.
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
Import QcVs QI1 QZ Qaq QbO Qpg QpQ QN Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.

Import ListNotations.

Lemma store_scratch {F}(s t:state 64 F) ev rec hp:
pair_packet s ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->heap_ptr_at s hp ->w2n hp<=scratchStart ->
store_observer s t ev rec ->
forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x.
Proof.
intros Pack Fr Gap Hp Hi Watch x Cell High.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;lia).
assert(Band:w2n rec+104<=w2n x /\(w2n x<w2n ev \/w2n x=w2n ev+88 \/w2n x=w2n ev+136)).
{ destruct(active_cell_shape_hp s ev rec hp x Pack Fr Hp Cell)as[H|[H|[->| ->]]];rewrite ?Off by lia;lia. }
apply Watch;[|exact High|lia|split;[|intro Eq;rewrite Eq,R32 in Band;lia]];
intros i I Eq;cbn[List.In]in I;rewrite Eq,Off in Band by lia;lia.
Qed.
End Qdqi.

Module QcVt.
Import Qcc QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qb4I QbMT Qb4J QbAa QQg Qp5 Qabi QWX QaG6 QrK QcVs Qdqi QLQ Qas QT QMy QhB Qiy Qap Qre QdR QaT QZ QYI Qih QaK Qcq QaE Qp9 Qlo QQ QcQ Qpg Qai Qct Qaf Qan QJ QaY QhL Qhf Qaa QN QG Qaz QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.

Theorem store_dispatch_placement input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
placed_frame_buffer s ev ->
observed_equal s t ev rec /\placeP t ev rec l /\placed_frame_buffer t ev /\
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & Slot & Account).
destruct(proj1 Target ev E)as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Safe:forall i,i=168 \/i=176 ->sstore_word ev (ev+n2w i)%w).
{ intros i I j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Off in Eq by lia;lia. }
assert(PlacedPost:G t /\startup_stack t ev rec).
{ destruct Position as[Pos|Pos].
- destruct(located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call (Safe _ (or_introl eq_refl))
ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
- destruct(created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call (Safe _ (or_introl eq_refl))
ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
}
destruct PlacedPost as(Gt & Stack).

assert(Watch:store_observer s t ev rec).
{ intros watch High Top Level Hand.
destruct Position as[Pos|Pos].
- exact(proj2(located_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
- exact(proj2(created_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
}
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
assert(Mono:forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->fp_floor(w2n fp)(globals t)).
{ intros fp Fp.
pose proof(reached_return_time _ _ _ _ Site)as Tick;rewrite Call in Tick;cbn[snd]in Tick.
refine(dispatch_fp_mono s t (w2n fp)lower None Code _ Call Logic.I ltac:(lia) _).
- intros p x args Sub Here LowX.
assert(Al:alloc_site p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start x p lower M Base U P Al(Qaa.reached_trans _ _ _ _ _ _ At Sub)LowX).
- exists fp;auto using N.le_refl. }
destruct(store_placement s t ev rec l Code Fetch Call Fr Gap (conj(proj1 X)(proj2(proj2 X))) Buf Stack Watch Mono)as(Obs & Place & Buffer).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
split;[exact Obs|split;[exact Place|split;[exact Buffer|]]].
exact(store_scratch s t ev rec hp (full_pair s ev rec (proj1(proj1(proj2 X)))) Fr Gap Hp Limit Watch).
Qed.
End QcVt.

Module Qdqj.
Import Qcc QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA9 QqJ QcdE QbSx QasX QaBC QzI Qp5 QWX QmL Qagn QbR5 QbR6 QrK Q1g QcVt Qgu Qas QT QMy Qap Qre Qbf QaK QaE Qp9 QQ Qai QJ Qaa QN QG Qaz QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Theorem ordered_after_sstore input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->

readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_sload_left s op) ->saved_pending s t j (fun _ op=>saved_sstore_left s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Pending.
refine(ordered_exclude x t j saved_sload_left (fun v=>v=85) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)as(((H & Xs) & C) & _).
destruct H as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l & X) & _).
pose proof(joint_frame bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as J.
pose proof(readable_same bs tx msg fence first x en Eq Ready)as Target.
pose proof J as(Ix & (child & rr & a & b & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf).
pose proof St as(E' & _);pose proof(proj1 Se)as Ee.
unfold active_child in Ev,E',Ee;rewrite Ev in E',Ee;injection E' as <-;injection Ee as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _).
rewrite <-(f_equal globals Eq:globals en=globals s)in Key.
destruct(store_dispatch_placement input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys (reached_trans _ _ _ _ _ _ At Site) Time N X (C ev rec tail Chain)
(proj1(meter_ranges x en Fuel Eq)) J SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before) Key
(proj1(proj2 Target)) (proj2(proj2(proj1 Ix))) Older Above Stop Target
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout) Buf)
as(Obs & Place & Buffer & Hot).
refine(ordered_local en u ev rec tail root stack bs tx msg fence first hp Chain N
(proj1(proj2 X)) Old Target (C ev rec tail Chain) Hp (proj1(proj1 Place)) Obs _).
intros base len A;left;exact(packet_headers_preserved en u ev rec Fr (proj1(proj1(proj2 X))) Hot base len A).
Qed.
End Qdqj.

Module Qdqk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QlA QqJ QQg QbYc QcdE QasX QaBC QzI Qamj QWX QaXR QbgL Qavx Qagn QbiV QbnL QrK Q1g Qbqs Qgu Qas QI1 QY QT Qav QMy QiD QdR QaT QZ Qbf Qih QaK Qak QaE Qp9 QQ QbO Qai QJ Qac Qaa QN QG Qgo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_tstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock sys ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->ordered_head s ->ordered_head t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call.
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
assert(Watch:forall i,i=72 \/i=80 ->
bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\gas_cell t rec i=gas_cell s rec i).
{ intros i Choice;destruct(short_saved_words ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:saved_copy_clear ev rec a).
{ refine(conj Slot(conj Unt(conj (proj1 Slot) _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(saved_tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand
(saved_slot_apart s ev rec a _ Slot(conj Live eq_refl))). }
intros Read Old.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp (conj Ev(conj Cur Spill)) N
(proj1(proj2 X)) Old Read (Chain ev rec tail(conj Ev(conj Cur Spill))) Hp (proj1(Watch 72(or_introl eq_refl))) _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x
D M Base Root Site Cut U P After Fr Gap Lo (proj1(proj1 X)) Fields Key Kpl PL Layout Fetch Call
(conj Cls(conj Unt(conj Rx Skip))) Hand Cell))).
Qed.

Theorem ordered_after_tstore input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
metered_head x ->readable_launcher bs tx msg fence first x ->ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_extcopy_left s op) ->saved_pending s t j (fun _ op=>saved_tstore_left s op).
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Read Edge Bad Pending.
refine(ordered_exclude x t j saved_extcopy_left (fun v=>v=93) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(ordered_tstore_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Cut After _ _ Kpl PL
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same _ _ _ _ _ x en Eq Read) Old).
- change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qdqk.

Module Qdql.
Import Qcc QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QTN Qbtc QqJ Qdqb Qdqc Qdqf QcdE Qdqg Qdqj Qdqk QaBC QzI Qp5 QWX Qbe5 Qagn QrK Qgu Qas QT QMy Qap Qre Qbf QaE Qp9 QQ Qab Qai QaN QJ Qaa QN QG QaF Qaz QdJ Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Theorem ordered_writers input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->

readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
ordered_head x ->~ordered_head t ->
guest_arenas x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->
Qbtc.log_pending s t j ->saved_pending s t j (fun _ op=>saved_log_left s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof(proj2(proj1(proj2 Before)))as Fields.
refine(ordered_after_log start x t bs pl rows n bo arr tx log buf address msg fence first lo j
M Hit Arena Good Ready B After Sep Bank Fuel Edge Bad _).
refine(ordered_after_sstore input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad _).
refine(ordered_after_sload input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad _).
refine(ordered_after_self input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time ltac:(lia) Fields B After Layout Sep Bank Joint Ready Edge Bad _).
refine(ordered_after_tstore input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time B After Fields Key Early PL Layout Sep Bank Joint Fuel Ready Edge Bad _).
refine(ordered_after_accounts input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo j
D Sys At U P Time ltac:(lia) B After KeyGap Sep Bank Joint Ready Fuel Edge Bad _).
exact(ordered_range input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo
D Fuel SP PL Mx Hit Arena Sep Bank Ready Good Run W Edge Bad Pending).
Qed.
End Qdql.

Module QcVu.
Import Qcc QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYb QaB0 QTN Qbtc QqJ Qb5g Qdqa Qdql QasX QaBC QzI QmQ Qp5 QWX QrK Q1g Qgu Qas QT QMy Qap Qre Qbf QaE Qp9 QQ Qai QaN QJ QN QG QaF Qaz QdJ Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Theorem order_routes input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->

readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
ordered_head x ->~ordered_head t ->
guest_arenas x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->
joint_live bs pl rows n bo arr tx log builder msg fence first (dec_clock t) ->
Qbtc.log_pending s t j ->switch_writer after_destruct_reads s t j.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Post Pending.
pose proof(ordered_writers input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending)as Mid.
destruct(ordered_after_destruct input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time ltac:(lia)
(readable_same bs tx msg fence first x s eq_refl Ready)
(proj1(proj2 Before))
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x s eq_refl Good)
B After (storage_layout_frame _ x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After eq_refl Layout) Post
(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep)
(selected_buffer _ x s eq_refl ltac:(change(clock x-1<=clock x);lia) Bank) Joint Edge Bad Mid)
as[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|].
destruct Pending as[Finish|(NC & _)];[now left|right;split;[exact NC|]].
destruct Other as((((((((Filter & Accounts) & Ext) & Store) & Self) & LoadNo) & Sstore) & Logs) & Kill).
destruct Filter as(AfterMem & Bytes).
destruct AfterMem as((((Bytes0 & NotEarly & Short & _) & _) & _) & _).
exists pc,op;refine(conj Pc(conj Fetch(conj NotEarly(conj Short _)))).
clear - Bytes Accounts Ext Store Self LoadNo Sstore Logs Kill.
unfold packet_writers in Bytes;cbn[List.In]in Bytes.
unfold after_destruct_reads;cbn[List.In];lia.
Qed.
End QcVu.

Module QbAB.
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
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

Lemma clock_identifies_prefix {F}(head a b:state 64 F):
Qb1.driver_prefix head a ->Qb1.driver_prefix head b ->
clock a=clock b ->a=b.
Proof.
intros A B Eq.
set(C:=fun z:state 64 F=>clock z=clock a ->a=z).
assert(Trace:forall t,Qb1.driver_prefix head t ->clock a<=clock t ->layout_trace head C t).
{ intros t P;induction P as[|x y Pr IH On Step];intro Le;[constructor|].
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T.
exact(layout_next head C x y (IH ltac:(lia)) Pr On ltac:(unfold C;lia) Step). }
exact(trace_through head C a b (Trace a A (N.le_refl _)) B (fun _=>eq_refl) ltac:(lia) (eq_sym Eq)).
Qed.

Lemma finish_work {F}(s t mid:state 64 F) k:
code s=guest_table -> evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
evaluate(frame_step_select,before_selection s)=(None,mid) ->has_word mid(strlit "done")(n2w 1) ->
cleanup_step s t k.
Proof.
intros C E W Sel Done.
destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & fin & b & [= <-] & Body & B & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body B) as (mid0 & j & h & Select & J & Finish & H & ->).
change(evaluate(frame_step_select,before_selection s)=(None,mid0))in Select.
rewrite Select in Sel;injection Sel as ->.
destruct (frame_step_selection _ _ _ Select J) as [(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change (k=2+(1+j+h)) in K;lia.
- destruct (frame_fetch_byte _ _ Call) as (byte & Byte).
assert (D:has_word u (strlit "done")(n2w 0)).
{ unfold has_word;rewrite (frame_call_preserves_done (frame_call_state (before_selection s) pc) u n C Call N).
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set (last:=st) in * end.
assert (Dl:has_word last (strlit "done")(n2w 0)).
{ unfold last,leave_local,has_word;cbn [set_locals set_var locals res_var].
repeat match goal with |- context [match ?x with Some _=>_ | None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold has_word in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.

Theorem exact_cleanup_switch {F}(head mid b:state 64 F):
mapped head ->reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->read_origin head mid b ->
exists x z j,Qb1.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,z) /\enters_loop frame_guard z=true /\
clock z=clock b /\state_frame b=state_frame z /\
source_work statement_steps frame_iteration(dec_clock x)=Some j /\cleanup_step (dec_clock x)z j.
Proof.
intros M Hit Done Run (pre & next & Pr & Enter & Iter & Next & _ & _ & Tick & _).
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
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).
assert(Ident:z=next)by exact(clock_identifies_prefix head z next (prefix_next head x z Past On Step)
(prefix_next head pre next Pr Enter Iter) Tick).
exists x,z,j;refine(conj Past(conj On(conj Step(conj _ (conj eq_refl(conj eq_refl(conj W _))))))).
- now rewrite Ident.
- exact(finish_work (dec_clock x) z mid j (proj1(path_mapped _ _ _ _ M (buffer_prefix_reached head x Past))) Step W Sel Done).
Qed.
End QbAB.

Module Qdqm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbwO QcBy Qb5g QFo QT QU Qba QbpP QaT Qfm Qbf QbF QcY Qaj Qa0 Qb1 QbA QaR QdF QaN Qer Qaf QJ Qac Qaer QbJ Qaa QN QG QaF QaqA QSY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

Lemma dispatch_route_exact {F}(u x:state 64 F):
follows_route dispatch_edges frame_iteration u frame_dispatch_call x ->
exists pc,eval u (gas_load(strlit "ev")0)=Some pc /\x=frame_call_state(before_selection u)pc.
Proof.
intros R.
destruct R as(q & a & Q & A & R);injection Q as <-.
destruct R as(q & b & Q & B & R);injection Q as <-.
assert(a=before_selection u).
{ exact(resume_before _ _ _ A). }
subst a.
destruct(seq_child_cases _ _ _ _ _ B)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
destruct R as(q & c & Q & C & R);injection Q as <-.
destruct R as(q & d & Q & D & R);injection Q as <-.
destruct R as(q & e & Q & E & R);injection Q as <-.
destruct R as(q & f & Q & F0 & R);injection Q as <-.
destruct R as(q & g & Q & G & _ & ->);injection Q as <-.
inversion C;subst;inversion D;subst;inversion E;subst;inversion F0;subst;inversion G;subst.
match goal with H:eval _ (Const _) = Some _ |- _ =>injection H as <- end.
eexists;split;[|reflexivity];assumption.
Qed.

Lemma dispatch_not_cleanup {F}(u x y z:state 64 F) j:
follows_route dispatch_edges frame_iteration u frame_dispatch_call x ->
code x=guest_table ->evaluate(frame_dispatch_call,x)=(None,y) ->~cleanup_step u z j.
Proof.
intros Path Code Call (mid & t & r & Step & Done & _).
destruct(resume_selection u x y Path Code Call)as(v & Sel & Frame & T & Keys).
rewrite Step in Sel;injection Sel as <-.
unfold has_word in Done;rewrite(Keys _ (or_introl eq_refl))in Done.
pose proof(bind_same u (strlit "done")(n2w 0))as Off.
unfold has_word in Off;unfold before_selection in Done;rewrite Off in Done;discriminate Done.
Qed.

Import SourceSemantics.

 
Theorem exact_dispatch_switch (start sys head a b:state 64 HostMemory.HostMemory) (op:word 8) codes:
code start=guest_table ->reached QG.entry_call start system_body sys ->
reached system_body sys driver head ->reached driver head frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->read_origin head a b ->
List.In(w2n op)codes ->~priced_stack_at a op ->
exists x y j,Qb1.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
clock y=clock b /\state_frame b=state_frame y /\
source_work statement_steps frame_iteration(dec_clock x)=Some j /\
switch_writer codes (dec_clock x)y j.
Proof.
intros C Base Hd At Fetch Run (pre & next & _ & _ & _ & Next & _ & _ & Tick & _) I Price.
destruct(recover_relative_route _ _ _ _ system_body start sys a dispatch_iteration_route
ltac:(vm_compute;reflexivity) C Base (reached_trans _ _ _ _ _ _ Hd At))as(iter & Seen & R).
destruct(system_iteration_prefix start sys iter C Base Seen)as(h & x & Visit & Past & On & Eq).
assert(h=head)by(exact(unique_system_driver sys h head (path_code _ _ C _ _ Base) Visit Hd)).
subst h iter.
pose proof(path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Base (reached_trans _ _ _ _ _ _ Hd At)))as Code.
destruct(resume_iteration _ a b R Code Run)as(y & Step & Frame & T & Guard).
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).
exists x,y,j;refine(conj Past(conj On(conj Step(conj _ (conj T(conj (eq_sym Frame)(conj W _))))))).
- destruct(frame_loop_enter next Next)as(v & _ & _ & Pos).
unfold enters_loop in On|-*;rewrite Guard,T,Tick.
change(eval(dec_clock x)frame_guard)with(eval x frame_guard).
rewrite (proj2(N.eqb_neq _ _)Pos).
destruct(frame_loop_enter x ltac:(exact On))as(w & G & NW & _).
rewrite G in On|-*.
apply Bool.andb_true_iff in On;apply Bool.andb_true_iff;split;[exact(proj1 On)|reflexivity].
- right;split;[exact(dispatch_not_cleanup _ _ _ _ j R Code Run)|].
destruct(dispatch_route_exact _ _ R)as(pc & Pc & ->).
exists pc,op;refine(conj Pc(conj Fetch(conj _ (conj _ I)))).
+ intro Early;apply Price;right;left;exact Early.
+ intro Short;apply Price;right;right;exact Short.
Qed.
End Qdqm.

Module QcVv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi QbAB Qdqm Qb5g QbAA QFo Qas QT Qbf QbF Qb1 QbA QQ QaR QbO QjA QaN Qer QJ QN QG QaF.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (read_head (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma exact_reads (start sys head:S) cut codes:
let main:=function_body guestFn_process_unchecked_system_transaction in
code start=guest_table ->mapped head ->reached QG.entry_call start main sys ->reached main sys driver head ->
(forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
clock y=cut ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
switch_writer codes (dec_clock x)y j ->RH y) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first codes head cut.
Proof.
intros main C Mh Sys Path Read;split.
- intros a b Hit Done Run End Origin _ _ _.
destruct(exact_cleanup_switch head a b Mh Hit Done Run Origin)
as(x & y & j & Pr & On & Step & Next & Time & Frame & Work & Clean).
exact(read_frame bs pl rows n bo arr tx log builder msg fence first y b Frame
(Read x y j Pr On Step Next (eq_trans Time End) Work (or_introl Clean))).
- intros a b op Hit Fetch Run End Origin _ _ In.
assert(Recover:~priced_stack_at a op ->RH b).
{ intro Price.
destruct(exact_dispatch_switch start sys head a b op codes C Sys Path Hit Fetch Run Origin In Price)
as(x & y & j & Pr & On & Step & Next & Time & Frame & Work & Case).
exact(read_frame bs pl rows n bo arr tx log builder msg fence first y b Frame
(Read x y j Pr On Step Next (eq_trans Time End) Work Case)). }
split;[intros _ _ _ _ No _;exact(proj1(Recover No))|intros _ _ _ _ _ No;exact(proj2(Recover No))].
Qed.
End Residual.
End QcVv.

Module QcVw.
Import QccK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbwO QcBy Qb5g QFo QT QU Qba QbpP QaT Qfm Qbf QbF QcY Qaj Qa0 Qb1 QbA QaR QdF QaN Qer Qaf QJ Qac Qaer QbJ Qaa QN QG QaF QaqA QSY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import SourceSemantics.
Import Qbla Qagn Qfm Qa1R QmQ Qer Qqn Qx9 Qea QdZ.
Import QQ QrS QbYb QrD QaXO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma switch_launch (s t:S) j:
mapped s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some j ->
switch_writer after_destruct_reads s t j ->
cleanup_step s t j \/record_launch s t.
Proof.
intros M Run W [Finish|(NC & pc & op & Pc & Fetch & NE & NS & Bytes)];[now left|right].
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(q & u & byte & k & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)(reached_root _ _)Run W NC Pc)as Site.
set(en:=frame_call_state(before_selection s)pc)in *.
assert(Early:~early_dispatch_exit en op)by exact NE.
assert(Short:~short_stack_at en op)by exact NS.
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes.
unfold after_destruct_reads in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros [Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] & J)|([] & Sw)]]]]];try (cbn[jump_byte extended_swap_byte]in *;lia).
exact(launch_outside_stack_effect op Launch Test).
Qed.
End QcVw.

Module Qbdl.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QmO QY QwQ QbE Qavd QhB QiZ Qyb Qc6 QZ Qbf QbF Qdl QaK Qb1 QbA QoS QcQ QdF QsZ Qro Qvd QbD Qks Ql7.
Import Qa9X Qag Qac.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition published_mark (s:S):Prop:=
forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->saved_mark s r.

Lemma published_data (s t:S):memory_globals t=memory_globals s ->published_mark s ->published_mark t.
Proof.
intros Eq Old;unfold published_mark,saved_mark,gas_cell.
rewrite(f_equal fst Eq:memory t=memory s),(f_equal snd Eq:globals t=globals s);exact Old.
Qed.

Lemma publish_mark (entry final t:S) child cr sp prev:
w2n cr+104<=w2n child ->w2n sp<=w2n prev ->
gas_cell entry cr 48=panSem.Word sp ->gas_cell entry cr 8=panSem.Word prev ->
FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) ->
observed_equal entry final child cr ->memory_globals t=memory_globals final ->published_mark t.
Proof.
intros Gap Bound Saved Link C Obs Back;apply(published_data final t Back).
intros r R;rewrite C in R;injection R as <-;right.
change(w2n(theWord(gas_cell final cr 48))<=w2n(theWord(gas_cell final cr 8))).
assert(K:forall i,i<64 ->i<>32 ->gas_cell final cr i=gas_cell entry cr i).
{ intros i B D;exact(Obs _(band_observes_link child cr cr i Gap (or_introl eq_refl) B D)). }
rewrite !K by lia;rewrite Saved,Link;exact Bound.
Qed.
End Qbdl.

Module Qbi8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Que QQj QNb QQ Qi0 QN Qad Qae.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.


Definition deletion_extent {F}(s:state 64 F) ev:Prop:=
forall top,heap_ptr_at s top ->forall b len,relocated_segment s ev b len ->
24<=len /\w2n b+len<=w2n top.

Lemma ready_extent {F}(s:state 64 F) ev tab k n o c size stride:
gas_cell s ev 136=panSem.Word tab ->deletion_ready s tab k n o c size stride ->
deletion_extent s ev.
Proof.
intros Pub (keys & nodes & ord & pos & next & root & tag & cap & (_ & Head & Lay & _) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)
top Ptr b len (d & x & y & z & q & Sl & K0 & N0 & O0 & C0 & Bound & Low & -> & End).
rewrite Pub in Sl;injection Sl as <-.
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
rewrite(proj2 Ks)in K0;injection K0 as <-.
rewrite(proj2 Ns)in N0;injection N0 as <-.
rewrite(proj2 Os)in O0;injection O0 as <-.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in C0;injection C0 as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Place as[(_ & _ & _ & _ & A & _)|(_ & A & B & hp & H & U & _)].
- change(w2n heap_limit)with scratchStart in A;lia.
- unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;lia.
Qed.
End Qbi8.

Module Qa9Y.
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
Import QaBC Qbi8 Qro Ql7 Qih Qad Qi0 QNm Qam QY Que Qs6 QT QN Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma ordered_active_sep (s:state 64 HostMemory) ev rec tail:
packets_ordered s ((ev,rec)::tail) ->full_packet s ev rec ->tail_full s tail ->
active_sep s ev tail.
Proof.
intros (_ & Order) (tab & ok & on & oo & oc & size & stride & Pub & R & (Lo & ON & NK & KT & _) & _) Tl
tab0 st Tab St Sm p r b len I Rel a (Base & Bound).
rewrite Pub in Tab;injection Tab as <-.
destruct(ready_stride _ _ _ _ _ _ _ _ R)as(S8 & SB).
rewrite S8 in St;injection St as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst st.
destruct(Tl p r I)as(d & k & n & o & c & z & w & Pd & Rd & _).
assert(Low:w2n a+8<=scratchStart).
{ destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (hp & Hp & _ & Limit) & _).
pose proof(ready_extent s p d k n o c z w Pd Rd hp Hp b len Rel)as(_ & End).
change(w2n hp<=scratchStart)in Limit;lia. }
intros keys nodes ord cap K N O C Small.
pose proof R as(keys' & nodes' & ord' & pos & next & root & tag & cap' & (O' & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as <-.
rewrite(proj2 Ns)in N;injection N as <-.
rewrite(proj2 Os)in O;injection O as <-.
change(w2n heap_limit)with scratchStart in *.
destruct Place as[(Ek & En & Eo & Ec & Hn & _)|(Sk & KE & NO & top & Pt & End & Limit)].
- subst ok on oo oc;unfold seg_apart;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.

assert(Seg:relocated_segment s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _ (conj eq_refl _))))))));lia. }
pose proof(Order _ _ (or_introl Seg) p r I b len (or_introl Rel))as Earlier.
unfold seg_apart;repeat split;left;lia.
Qed.
End Qa9Y.

Module QaTQ.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QIP QkP QauX QapP QaBC Qa9Y QY QiZ Qih Qdl QaK QacT QcQ Qro Q4N QNx Qhf QbD Qks.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.

Definition packet_placement (t:S) ev rec :=
exists l,bank_placement t ev rec l /\gas_cell t ev 88=panSem.Word l.

Lemma launch_reassemble (start s t:S) ev rec tail root stack bs tx msg fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
launch_result s t ev rec ->banked_launch_head start t ->ordered_head t ->
packet_state t ev rec tail ->parked_packets t tail ->
reserved_chain t bs tx msg fence first ((ev,rec)::tail) ->
packet_placement t ev rec ->
(~active_child t ev ->~packet_loss_shape t /\
forall c r,active_child t c ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->
full_packet t c r /\packet_placement t c r) ->
reserved_full_head start t bs tx msg fence first /\
forall c r frames,current_chain t c r frames ->frames=tail \/frames=(ev,rec)::tail.
Proof.
intros C N (Obs & _ & Route) Bank Order (Fp & Tl & Sep) Park Res Parent Child.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
destruct Route as[(Et & Ct & _)|(child & fresh & kind & m & Et & Ct & _ & _ & Below & NZ & Link & _)].
- destruct Parent as(l & Place & Slot).
split.
+ exact(reserved_pushed_head start t ev rec tail l bs tx msg fence first Bank
(conj Et(conj Ct Sp))Res Fp Tl Sep Place Slot Park).
+ intros c r frames (E & R & Chain).
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-;now left.
- assert(Diff:~active_child t ev).
{ unfold active_child in *;intro E;rewrite Et in E;injection E as <-.
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _);lia. }
destruct(Child Diff)as(Empty & Ready).
destruct(Ready child fresh Et Ct)as(Full & l & Place & Slot).
pose proof(spill_child t child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:current_chain t child fresh ((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(tail_full_push t ev rec tail Fp Tl)as All.
split.
+ refine(reserved_pushed_head start t child fresh _ l bs tx msg fence first Bank Ct0 _ Full All
(ordered_active_sep t child fresh _ (proj1(Order _ _ _ Ct0)) Full All) Place Slot
(conj Parent(conj Sep Park))).
destruct Res as(owns & T & Kept);exists owns;split;[exact T|].
intros p r [Pair|I] b len Rel.
* injection Pair as <- <-;exfalso;apply Empty;exists child;split;[exact Et|left;exists b,len;now left].
* exact(Kept p r I b len Rel).
+ intros c r frames (E & R & Chain).
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t child fresh _ Ch _ Chain)as Eq;injection Eq as <-;now right.
Qed.
End QaTQ.

Module QcVx.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QmO QaBC Qavd QhB QiZ Qyb Qc6 QZ Qbf QbF Qdl QaK Qb1 QbA QoS QcQ QdF QsZ Qro Qac Qvd QbD Qks Ql7.
Import QauX QapP QaA9 Qpg.
Import Qa9X.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbnX.
Import Parameters.

 
Lemma ordered_launch (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->ordered_head s ->launch_result s t ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(~active_child t ev ->~packet_loss_shape t /\forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->saved_mark t r) ->ordered_head t.
Proof.
intros C N Pack Old (Obs & _ & Route) Cells Fresh.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(packet_headers_preserved s t ev rec Fr (proj1 Pack) Cells)as Parent.
destruct Route as[(Et & Ct & _)|(child & fresh & kind & msg & Et & Ct & _ & _ & Below & NZ & Link & _)].
- intros e top rest (E & R & Chain).
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & _ & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
pose proof(proj1(proj2 Pack))as Full.
split;[|exact(nested_mark_transport s t ev rec tail root stack N Obs (proj2(Old ev rec tail C)))].
apply(packets_ordered_back s t _ (proj1(Old ev rec tail C))).
intros p r [Pair|I].
+ injection Pair as <- <-;exact Parent.
+ destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fp).
exact(parked_allocations_high s t ev p r High Fp Above (Full p r I)).
- assert(Diff:~active_child t ev).
{ unfold active_child in *;intro E;rewrite Et in E;injection E as <-;lia. }
refine(ordered_push s t ev rec tail root stack child fresh kind msg C N Pack Old Et Ct (proj2(Fresh Diff) fresh Ct) NZ Link Obs Parent _).
intros b len Alloc;apply(proj1(Fresh Diff)).
+ exists child;split;[exact Et|left;exists b,len;exact Alloc].
Qed.
End QcVx.

Module Qa10.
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
Import QPg Qa4t QauX QT QU Qfc Qee QhB Qnw Qkp QaT QZ QbM Qaq QaK Qjf QQ QbO QaN QJ Qac Q3d QmC QN QEg QaF QhV Qjt.
Import Qbdl.
Import QaTQ Qa8 QY.
Import QuO QcQ.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Import Qaut QapP QcVx QaBC QbnX Qro QsZ QTC Qih Qad Qpg QcQ Qdl.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qdm.
Definition caller_placement (t:S) ev rec :=
packet_placement t ev rec /\ (active_child t ev ->executing_stack_state t ev rec) /\
(~active_child t ev ->forall base stack tail,nested_frames base stack ((ev,rec)::tail) ->parked_bank(memory t)ev rec tail=true).

Definition frozen_launch (a y:S) ev :=
forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory y p=memory a p.

Definition launch_evidence (s t:S) ev rec :=
launch_result s t ev rec /\ caller_placement t ev rec /\ frozen_launch s t ev /\ (~active_child t ev ->~packet_loss_shape t).
Definition launch_history (s t:S):Prop :=
ordered_head t /\ forall ev rec tail,current_chain s ev rec tail ->launch_evidence s t ev rec.

Theorem launch_order_dispatch op main(start a out:S)ev rec tail root stack hp:
current_chain a ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state a ev rec tail ->ordered_head a ->heap_ptr_at a hp ->scratchStart<=w2n rec ->
List.In op [240;241;242;244;245;250] ->
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return r),y) ->
launch_result a y ev rec /\caller_placement y ev rec /\frozen_launch a y ev /\(~active_child y ev ->~packet_loss_shape y /\published_mark y)) ->
(forall h y exn,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
launch_fault a y ev rec /\caller_placement y ev rec /\frozen_launch a y ev) ->
evaluate(frame_dispatch_call,a)=(None,out) ->ordered_head out /\launch_evidence a out ev rec.
Proof.
intros C N Pack Old Hp Low Kind Site Fetch M Fe Gap Success Failed Call.
enough(Aux:caller_placement out ev rec /\frozen_launch a out ev /\ (~active_child out ev ->~packet_loss_shape out /\published_mark out)).
{ destruct Aux as(Placed & Aux).
pose proof(activation_credit_dispatch op main start a out ev rec Kind Site Fetch M Fe Gap
(fun h y r V E R=>proj1(Success h y r V E R))
(fun h y ex V E R=>proj1(Failed h y ex V E R)) Call)as Meter.
exact(conj(ordered_launch a out ev rec tail root stack C N Pack Old Meter (proj1 Aux) (proj2 Aux))
(conj Meter(conj Placed(conj(proj1 Aux)(fun Lost=>proj1(proj2 Aux Lost)))))). }
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:activation_opcode op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(opcode_installed op Valid))as Fn.
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(handler_return_gen main start en z op _ _ rv (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & val & Visit & Eq & Eval & Fin).
change(caller_placement (state_frame z) ev rec /\frozen_launch a (state_frame z) ev /\ (~active_child (state_frame z) ev ->~packet_loss_shape (state_frame z) /\published_mark (state_frame z))).
rewrite Fin;exact(proj2(Success x y val Visit Eq Eval)).
- destruct(handler_exception_gen main start en z op _ _ exn (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Both:launch_fault a z ev rec /\caller_placement z ev rec /\frozen_launch a z ev).
{ change(launch_fault a (state_frame z) ev rec /\caller_placement (state_frame z) ev rec /\frozen_launch a (state_frame z) ev).
rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Bad & ((l & Pl & Slot) & Still & _) & Keep).
destruct Bad as(Ez & Cz & Bz & Obs & Len & Pay).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
change(caller_placement (state_frame out) ev rec /\frozen_launch a (state_frame out) ev /\ (~active_child (state_frame out) ev ->~packet_loss_shape (state_frame out) /\published_mark (state_frame out))).
rewrite End;split.
{ change(caller_placement u ev rec).
split.
2:{ split.
2:{ intro No;apply False_ind;apply No;unfold active_child;rewrite Keys by(now left);exact Ez. }
intros _;exact(executing_stack_exception entry u ev rec err v Mz Fe Gap (Still Ez) Arg Exec). }
assert(Same:forall i,List.In i [8;88;232] ->gas_cell u ev i=gas_cell z ev i).
{ intros i I;unfold gas_cell;apply Words;split.
- intros off Off SameAddr;apply offset_equal in SameAddr;change(dimword 64)with 18446744073709551616 in *;
cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap). }
split.
+ intros p Own High;rewrite <-(Keep p Own High);apply Words.
exact(cell_handler_outside a ev rec hp p (full_pair a ev rec (proj1 Pack)) Fe Hp Low Own).
+ intros No;exfalso;apply No;change(active_child u ev);unfold active_child.
rewrite Keys by(now left);exact Ez.
Qed.
End Qa10.
