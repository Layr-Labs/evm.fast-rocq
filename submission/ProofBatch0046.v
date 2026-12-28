From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0024 ProofBatch0004 ProofBatch0015 ProofBatch0025 ProofBatch0026 ProofBatch0009 ProofBatch0028 ProofBatch0022 ProofBatch0005 ProofBatch0027 ProofBatch0036 ProofBatch0012 ProofBatch0018 ProofBatch0035 ProofBatch0016 ProofBatch0007 ProofBatch0023 ProofBatch0006 ProofBatch0045 ProofBatch0042 ProofBatch0037 ProofBatch0003 ProofBatch0008 ProofBatch0019 ProofBatch0001 ProofBatch0043 ProofBatch0011 ProofBatch0030 ProofBatch0041 ProofBatch0033 ProofBatch0013 ProofBatch0020 ProofBatch0038 ProofBatch0044 ProofBatch0039 ProofBatch0029 ProofBatch0031 ProofBatch0034 ProofBatch0010 ProofBatch0017 ProofBatch0032.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src Require option.

Module QSk.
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
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj Qdl.
Import lemmas.
Import QFe QhI.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import Qg1 Qa1 QsO.
Import Qa5 Qbs Qrm QbVT Qaac.
Definition message_flag_argument n:exp 64:=panLang.RStruct[panLang.Const(n2w n);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
End QSk.

Module QQN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qaq QaM Qd7 QciN QSV QLJ QQ QbW QdT Qat QaB QY QN Qbq.
Open Scope N_scope.
Fixpoint pointer_suffix n(p:prog 64):prog 64:=match n with O=>p|S k=>match p with
|Seq _ b|DecCall _ _ _ _ b=>pointer_suffix k b|_=>Skip end end.
Fixpoint pointer_bindings n(p:prog 64):bool:=match n with O=>true|S k=>match p with
|Seq a b=>frame_statement a && framed(strlit "e")a &&framed(strlit "msg")a &&pointer_bindings k b
|DecCall name _ _ _ b=>negb(bool_decide(strlit "e"=name)) &&negb(bool_decide(strlit "msg"=name)) &&pointer_bindings k b
|_=>false end end.
Definition pointer_result {F} p:=forall(s t:state 64 F) child msg ret,mapped s ->
scratch_order(w2n child)(globals s) ->has_word s(strlit "e")child ->has_word s(strlit "msg")msg ->
w2n child+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->gas_cell t child 112=panSem.Word msg.
Local Opaque evaluate guest_table constructor_routines.
Lemma pointer_prefix {F} n p:pointer_bindings n p=true ->arena_check constructor_routines p=true ->
@pointer_result F (pointer_suffix n p) ->@pointer_result F p.
Proof.
revert p;induction n as[|n IH];intros p B A Tail;[exact Tail|];destruct p;try discriminate B.
- cbn [pointer_bindings] in B;repeat rewrite andb_true_iff in B;destruct B as(((Exit & E) & Msg) & Next).
cbn [arena_check] in A;apply andb_true_iff in A as(L & R).
intros st t child m ret M Ord Base Arg Room Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as[[r|]u] eqn:First;[injection Run as -> ->;exfalso;exact(frame_statement_exit p1 Exit _ _ _ First)|].
apply(IH p2 Next R Tail u t child m ret (mapped_preserved _ _ _ _ First M));try assumption.
+ exact(credit_check_sound _ (order_unrelated _) _ (constructor_routines_order _) _ L _ _ _ M Ord First Logic.I).
+ unfold has_word;rewrite(framed_sound _ _ E _ _ _ First Logic.I);exact Base.
+ unfold has_word;rewrite(framed_sound _ _ Msg _ _ _ First Logic.I);exact Arg.
- cbn [pointer_bindings] in B;repeat rewrite andb_true_iff in B;destruct B as((E & Msg) & Next).
cbn [arena_check] in A;apply andb_true_iff in A as(L & R).
intros st t child mval ret M Ord Base Arg Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & last & _ & Look & Call & Rest & ->).
rewrite(proj1 M) in Look.
lazymatch type of Rest with evaluate(_,?en)=_=>apply(IH p Next R Tail en last child mval ret (mapped_preserved _ _ _ _ Call M));try assumption end.
+ exact(constructor_routines_order _ _ L _ _ _ _ Look (dec_clock st) z val M Ord Call).
+ unfold has_word;cbn [set_var set_locals locals];rewrite(slot_update_unequal _ _ _ _ E);exact Base.
+ unfold has_word;cbn [set_var set_locals locals];rewrite(slot_update_unequal _ _ _ _ Msg);exact Arg.
Qed.
Theorem constructor_returns_message {F}:@pointer_result F frame_constructor_tail.
Proof.
apply(pointer_prefix 15 frame_constructor_tail eq_refl constructor_order_checked).
change(@pointer_result F after_bitmap);intros s t child msg ret M (fp & sp & Fp & Sp & Ord) E Msg Room Run.
exact(frame_tail_message_pointer s t fp child msg ret M (ex_intro _ sp (conj Fp(conj Sp Ord))) E Msg Room Run).
Qed.
End QQN.

Module QJq.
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
Import QN QT QU QHK Qkk Qa8 QaI QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition log_stores:=match log_header with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma log_header_trace {F}(s:state 64 F) l data cap:
has_word s(strlit "l")l ->has_word s(strlit "p")data ->has_word s(strlit "cap")cap ->
store_trace s l (ValWord l) [(0,data);(8,n2w 0);(16,cap)] log_stores.
Proof.
unfold has_word;intros Hl Hp Hcap;cbv [log_stores log_header function_body guestFn_lst_new_scratch body store_trace];
repeat(split;[trace_field|]);trace_field.
Qed.
Theorem new_frame_log_list {F}(s t:state 64 F) fp sp rv:
code s=guest_table ->has_word s(strlit "esz")(n2w 8) ->has_word s(strlit "cap")(n2w 4) ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->evaluate(function_body guestFn_lst_new_scratch,s)=(Some(panSem.Return rv),t) ->
exists l data,rv=ValWord l /\w2n fp<=w2n data /\w2n data+32<=w2n l /\w2n l+24<=w2n sp /\
FLOOKUP(globals t)frame_key=Some(ValWord fp) /\FLOOKUP(globals t)scratch_key=Some(ValWord data) /\
gas_cell t l 0=panSem.Word data /\gas_cell t l 8=panSem.Word(n2w 0) /\gas_cell t l 16=panSem.Word(n2w 4).
Proof.
intros Code Size Cap Fp Sp Ord Run.
destruct(scratch_scope (strlit "l")(Const(n2w 24)) log_header s t fp sp rv Code Fp Sp Ord eq_refl Run)
as(u & fin & l & bytes & [= <-] & L & M & Cu & Gu & Low & End & Mt & Gt & Tail).
assert(Fu:FLOOKUP(globals u)frame_key=Some(ValWord fp))by(rewrite Gu,FLOOKUP_UPDATE;exact Fp).
assert(Su:FLOOKUP(globals u)scratch_key=Some(ValWord l))by(rewrite Gu,FLOOKUP_UPDATE;reflexivity).
set(mul:=Panop Mul [Var Local(strlit "esz");Var Local(strlit "cap")]:exp 64).
destruct(scratch_scope (strlit "p") mul log_stores u fin fp l rv Cu Fu Su Low eq_refl Tail)
as(v & z & data & sz & S & Lv & Mv & Cv & Gv & Floor & Fit & Mz & Gfin & Stores).
assert(Bytes:eval u mul=Some(ValWord(n2w 32))).
{ unfold mul;cbn[eval extra.OPT_MMAP];rewrite L,!FLOOKUP_UPDATE,Size,Cap;reflexivity. }
rewrite Bytes in S;injection S as <-.
assert(B:has_word v(strlit "l")l /\has_word v(strlit "p")data /\has_word v(strlit "cap")(n2w 4)).
{ unfold has_word;rewrite Lv,!FLOOKUP_UPDATE,L,!FLOOKUP_UPDATE;auto. }
destruct B as(Vl & Vd & Vc).
destruct(store_trace_sound v v z _ _ _ _ rv eq_refl (log_header_trace v l data _ Vl Vd Vc) Stores)as(-> & Gz & Mem).
exists l,data;split;[reflexivity|split;[exact Floor|split;[exact Fit|split;[exact End|]]]].
rewrite Gt,Gfin,Gz,Gv,!FLOOKUP_UPDATE;split;[exact Fu|split;[reflexivity|]].
unfold gas_cell;rewrite Mt,Mz;repeat split; (rewrite Mem,read_written_offset;[reflexivity|vm_compute;reflexivity|repeat constructor]).
Qed.
End QJq.

Module QU4.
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
Import QT QN QU Qat QaU Qkk QSV QHK QQ QcD Qag Qce QdV Qmc Qaj Qaq QaI Qh0 QzT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QLJ.
Definition saved_suffix {F} (limit:N) (p:prog 64):=forall (s t:state 64 F) fp floor e a ret,
mapped s -> scratch_below s fp floor -> has_word s (strlit "e") e -> w2n e+280<=dimword 64 ->
w2n floor<=w2n a<w2n e+limit -> evaluate(p,s)=(Some(panSem.Return ret),t) -> scratch_below t fp floor /\ memory t a=memory s a.
Lemma saved_suffix_store {F limit} off rhs p : limit<=w2n off<280 -> @saved_suffix F limit p ->
@saved_suffix F limit (Seq (Store (QU.increment (strlit "e") off) rhs) p).
Proof.
intros Off Safe s t fp floor e a ret M A E Room Band Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Put & Tail).
destruct (store_keeps_bindings _ _ _ _ Put) as (L & G).
assert (Au:scratch_below u fp floor) by (unfold scratch_below;rewrite G;exact A).
assert (Eu:has_word u (strlit "e") e) by (unfold has_word;rewrite L;exact E).
destruct (Safe u t fp floor e a ret (mapped_preserved _ _ _ _ Put M) Au Eu Room Band Tail) as (At & Eq).
split;[exact At|rewrite Eq].
apply (store_above s u (QU.increment (strlit "e") off) rhs (e+off)%w (w2n e+limit) M (increment_eval _ _ _ _ E));[unfold word_add;rewrite w2n_n2w,N.mod_small;lia|exact Put|lia].
Qed.
Lemma saved_suffix_return {F limit} : @saved_suffix F limit (panLang.Return (Var Local (strlit "e"))).
Proof. intros s t fp floor e a ret M A E Room Band Run;apply return_local_state in Run;subst t;split;[exact A|reflexivity]. Qed.
Lemma saved_suffix_bind {F limit} k f args tail : k<>strlit "e" -> @child_callee_safe F f args -> @saved_suffix F limit tail ->
@saved_suffix F limit (DecCall k One f args tail).
Proof.
intros Diff Call Safe s t fp floor e a ret M A E Room Band Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
destruct (Call s u vs pc ls sh fp floor a v M A (proj1 Band) V L B) as (Au & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (entry:=st) in Tail end.
assert (Eu:has_word entry (strlit "e") e) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact E).
destruct (Safe entry last fp floor e a ret (mapped_preserved _ _ _ _ B M) Au Eu Room Band Tail) as (At & Eq).
split;[exact At|exact (eq_trans Eq Mem)].
Qed.
Lemma saved_suffix_count {F limit} k args tail : k<>strlit "e" -> @saved_suffix F limit tail ->
@saved_suffix F limit (Seq (Call (Some(Some(Local,k),None)) (strlit "htab_count") args) tail).
Proof.
intros Diff Safe s t fp floor e a ret M A E Room Band Run.
set (p:=Call (Some(Some(Local,k),None)) (strlit "htab_count") args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(p,s)) as [[ex|] u] eqn:Call.
{ injection Run as -> ->;exfalso;exact (frame_statement_exit p eq_refl _ _ _ Call). }
assert (Eq:memory_globals u=memory_globals s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call.
destruct (extra.OPT_MMAP _ _) as [vs|] in Call;try discriminate Call;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L in Call;try discriminate Call.
destruct (clock s=?0) in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct (evaluate(b,_)) as [[res|] z] eqn:Body in Call;[destruct res|];try discriminate Call.
destruct (negb _) in Call;try discriminate Call;destruct (is_valid_value _ _ _ _) in Call;try discriminate Call;injection Call as <-.
rewrite (proj1 M) in L;exact (read_grant_sound _ _ (@no_reads_sound F) _ count_checked _ _ _ _ L _ _ _ (proj1 M:code (set_locals ls (dec_clock s))=guest_table) Body). }
pose proof (f_equal snd Eq) as G;change (globals u=globals s) in G.
assert (Au:scratch_below u fp floor) by (unfold scratch_below;rewrite G;exact A).
pose proof (assigned_call_keeps (strlit "e") k (strlit "htab_count") args ltac:(congruence) s e E) as Keep;unfold QSE.acts in Keep;fold p in Keep;rewrite Call in Keep.
destruct (Safe u t fp floor e a ret (mapped_preserved _ _ _ _ Call M) Au Keep Room Band Run) as (At & Last).
split;[exact At|exact (eq_trans Last (f_equal (fun d=>fst d a) Eq))].
Qed.

Definition after_logged_frame:=match after_bitmap with DecCall _ _ _ _ (Seq _ p)=>p|_=>panLang.Skip end.
Theorem log_header_survives_suffix {F}:@saved_suffix F 96 after_logged_frame.
Proof.
do 2(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply(saved_suffix_bind (strlit "del") _ _ _ ltac:(discriminate) (@child_table_safe F)).
do 3(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply(saved_suffix_bind (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_call_safe F _)).
apply saved_suffix_store;[split;vm_compute;congruence|].
apply saved_suffix_count;[discriminate|].
do 4(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply saved_suffix_return.
Qed.
End QU4.

Module QMn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QSV Qat QLJ QJq QU4 QaC QaI Qkk Qaj QQ Qa8 Qaq QZ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition fresh_frame_logs {F}(s:state 64 F)(e:word 64):=exists l data,
(exists fp,scratch_below s fp data) /\w2n data+32<=w2n l /\w2n l+24<=w2n e /\gas_cell s e 88=panSem.Word l /\gas_cell s l 0=panSem.Word data /\
gas_cell s l 8=panSem.Word(n2w 0) /\gas_cell s l 16=panSem.Word(n2w 4).
Theorem after_bitmap_logs {F}(s t:state 64 F) fp e rv:
mapped s ->scratch_below s fp e ->has_word s(strlit "e")e ->w2n e+280<=dimword 64 ->
evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->fresh_frame_logs t e.
Proof.
intros M (sp & Fp & Sp & Ord & Ceiling) Ev Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & ret & z & last & [= <-] & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(new_frame_log_list en z fp sp ret (proj1 M) eq_refl eq_refl Fp Sp Ord Call)
as(l & data & -> & Floor & Buf & Header & Fz & Sz & D & N & Cap)end.
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Store & Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:has_word entry(strlit "e")e /\has_word entry(strlit "logs")l)by
(unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base & Logs).
destruct(stored_word entry u _ (Var Local(strlit "logs")) _ _ (increment_eval entry _ e (n2w 88) Base) Logs Store)as(_ & Pub & Other).
destruct(store_keeps_bindings _ _ _ _ Store)as(Loc & Gl).
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor (N.le_refl _))))).
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Store (mapped_preserved _ _ _ _ Call M))).
assert(Fr:forall a,w2n data<=w2n a<w2n e+96 ->memory last a=memory u a).
{ intros a Range;exact(proj2(log_header_survives_suffix u last fp data e a rv Mu Au Eu Room Range Tail)). }
assert(Fields:forall i,i<=16 ->gas_cell last l i=gas_cell z l i).
{ intros i I;unfold gas_cell;rewrite Fr.
- apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- rewrite frame_slot_offset by lia;lia. }
exists l,data;split.
- exists fp;exact(proj1(log_header_survives_suffix u last fp data e (e+n2w 88)%w rv Mu Au Eu Room ltac:(rewrite frame_slot_offset by lia;lia) Tail)).
- split;[exact Buf|split;[lia|]].
change(gas_cell last e 88=panSem.Word l /\gas_cell last l 0=panSem.Word data /\
gas_cell last l 8=panSem.Word(n2w 0) /\gas_cell last l 16=panSem.Word(n2w 4)).
split;[unfold gas_cell;rewrite Fr;[exact Pub|rewrite frame_slot_offset by lia;lia]|].
rewrite !Fields by lia;auto.
Qed.
End QMn.

Module QQZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qaq QaM Qd7 QciN QSV QLJ QQ QbW QdT Qat QaB QY QN Qbq.
Open Scope N_scope.
Import QQN Qac QMn.
Section ConstructorPost.
Context {F:Type} (observe:state 64 F->word 64->Prop).
Definition constructor_post p:=forall(s t:state 64 F) child msg ret,mapped s ->
scratch_order(w2n child)(globals s) ->has_word s(strlit "e")child ->has_word s(strlit "msg")msg ->
w2n child+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->observe (state_frame t) child.
Local Opaque evaluate guest_table constructor_routines.
Lemma constructor_prefix_post n p:pointer_bindings n p=true ->arena_check constructor_routines p=true ->
constructor_post (pointer_suffix n p) ->constructor_post p.
Proof.
revert p;induction n as[|n IH];intros p B A Tail;[exact Tail|];destruct p;try discriminate B.
- cbn [pointer_bindings] in B;repeat rewrite andb_true_iff in B;destruct B as(((Exit & E) & Msg) & Next).
cbn [arena_check] in A;apply andb_true_iff in A as(L & R).
intros st t child m ret M Ord Base Arg Room Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as[[r|]u] eqn:First;[injection Run as -> ->;exfalso;exact(frame_statement_exit p1 Exit _ _ _ First)|].
apply(IH p2 Next R Tail u t child m ret (mapped_preserved _ _ _ _ First M));try assumption.
+ exact(credit_check_sound _ (order_unrelated _) _ (constructor_routines_order _) _ L _ _ _ M Ord First Logic.I).
+ unfold has_word;rewrite(framed_sound _ _ E _ _ _ First Logic.I);exact Base.
+ unfold has_word;rewrite(framed_sound _ _ Msg _ _ _ First Logic.I);exact Arg.
- cbn [pointer_bindings] in B;repeat rewrite andb_true_iff in B;destruct B as((E & Msg) & Next).
cbn [arena_check] in A;apply andb_true_iff in A as(L & R).
intros st t child mval ret M Ord Base Arg Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & last & _ & Look & Call & Rest & ->).
rewrite(proj1 M) in Look.
lazymatch type of Rest with evaluate(_,?en)=_=>apply(IH p Next R Tail en last child mval ret (mapped_preserved _ _ _ _ Call M));try assumption end.
+ exact(constructor_routines_order _ _ L _ _ _ _ Look (dec_clock st) z val M Ord Call).
+ unfold has_word;cbn [set_var set_locals locals];rewrite(slot_update_unequal _ _ _ _ E);exact Base.
+ unfold has_word;cbn [set_var set_locals locals];rewrite(slot_update_unequal _ _ _ _ Msg);exact Arg.
Qed.
End ConstructorPost.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import Qc6 QQM Qk3 QQ Qkk QJC QzT.
Import Qca Qhe Qd7 QbM.
Import QQN QbW Qat QaB.
Theorem frame_new_observation {F} (observe:state 64 F->word 64->Prop) (s t:state 64 F) msg ret:constructor_post observe after_bitmap ->mapped s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\scratch_order (w2n child) (globals t) /\ handler_frame_cells child /\observe (state_frame t) child.
Proof.
intros Post Map Msg Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & m & u & last & _ & _ & Mark & Next & ->).
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Mark Map).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Next) as(vs' & pc' & ls' & rt' & m' & v & last' & _ & _ & Mark' & Next' & ->).
assert(Mv:mapped v) by exact(mapped_preserved _ _ _ _ Mark' Mu).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Next') as(args & b & locals' & sh & child & z & last'' & Args & Look & Alloc & Rest & ->).
injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code v) in Look;rewrite(proj1 Mv),scratch_lookup_sized in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(mapped_preserved _ _ _ _ Alloc Mv) as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a) in Alloc end.
destruct(scratch_sized_return (n2w 280) alloc_entry _ _ (proj1 Mv) eq_refl Alloc) as(p & low & _ & Fl & Above & _ & -> & _ & G).
set(child:=scratch_base(n2w 280)p) in *.
assert(Order:scratch_order (w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a) in Rest end.
assert(Base:has_word en (strlit "e") child) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:has_word en(strlit "msg")msg).
{ unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg. }
assert(Cells:handler_frame_cells child).
{ apply constructor_cells.
+ exact(constructor_writes_sound _ _ _ (proj1 constructor_required_stores) en last'' child ret Mz Base Rest).
+ exact(constructor_writes_sound _ _ _ (proj2 constructor_required_stores) en last'' child ret Mz Base Rest). }
exists child;split.
- eapply(returns_binding_sound _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(constructor_tail_order (w2n child) en last'' _ Mz Order Rest Logic.I)|split;[exact Cells|]].
exact(constructor_prefix_post observe 15 frame_constructor_tail eq_refl constructor_order_checked Post en last'' child msg ret Mz Order Base K (proj1 Cells) Rest).
Qed.
Theorem frame_new_publishes_logs {F}(s t:state 64 F) msg ret:
mapped s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\scratch_order(w2n child)(globals t) /\handler_frame_cells child /\fresh_frame_logs t child.
Proof.
apply(frame_new_observation fresh_frame_logs).
intros en z child m rv M (fp & sp & Fp & Sp & Ord) Base _ Room Run.
exact(after_bitmap_logs en z fp child rv M (ex_intro _ sp (conj Fp(conj Sp Ord))) Base Room Run).
Qed.
End QQZ.

Module QTG.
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
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import Qc6 QQM Qk3 QQ Qkk QJC QzT.
Import Qhe Qdk.
Theorem frame_open_tail_above_cursor {F} (s t:state 64 F) floor child parent kind msg ret :
code s=guest_table -> child_arena s floor -> continuation_word s ->
has_word s (strlit "parent") parent -> has_word s (strlit "child") child ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(frame_open_tail,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n floor) /\
(forall a,w2n floor<=w2n a -> memory t a=memory s a).
Proof.
intros C (fp & sp & Fp & Sp & Order & Below) Prev P Ch K M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 104) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & lo & Hi & Low & _ & Room & -> & Mem & Gl).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in Hi;rewrite Sp in Hi;injection Hi as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord lo)) in Low;rewrite Fp in Low;injection Low as <-.
specialize (Room Order);set (rec:=scratch_base (n2w 104) sp) in *.
change (w2n rec+104<=w2n sp) in Room.
assert (Al:aligned 3 rec=true) by (unfold rec,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (R:has_word v (strlit "rec") rec) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Tail) as (vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn [extra.OPT_MMAP eval] in Args;rewrite R in Args;injection Args as <-.
destruct (clear_word_call v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl (eq_trans Cu C) L Al ltac:(pose proof (w2n_lt sp);lia) Zero) as (Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set (entry:=st) in Finish end.
destruct Prev as (prev & Prev).
assert (Now:FLOOKUP (globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change (FLOOKUP (globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change (FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct (install_continuation_footprint entry z rec parent prev child kind msg ret) as (_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve [unfold entry,v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
split;[exists rec;split;[exact Cur|lia]|intros a Above].
change (memory z a=memory s a);rewrite Other.
- change (memory w a=memory s a);rewrite Clean by (right;lia);exact (f_equal (fun m=>m a) Mem).
- intros off Off Eq;subst a;assert (off<=40) by (cbn in Off;intuition lia).
rewrite frame_slot_offset in Above by (pose proof (w2n_lt sp);lia);lia.
Qed.
End QTG.

Module QF7.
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
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import Qc6 QQM Qk3 QQ Qkk QJC QzT.
Import Qca Qhe Qd7 QbM.
Import QQN QbW Qat QaB.
Import QQZ QTG Qkn QMn QLJ.
Theorem frame_open_places_fresh_log_buffer {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ handler_frame_cells child /\
fresh_frame_logs t child /\
(forall header buffer,gas_cell t child 88=panSem.Word header ->gas_cell t header 0=panSem.Word buffer ->
w2n rec+104<=w2n buffer).
Proof.
intros Map Ev Cont K Msg E.
destruct(frame_open_record_order s t ret (proj1 Map) E) as(_ & saved & CurSaved & EndOrder).
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_publishes_logs entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & l & data & (fp & sp & Fp & Sp & Ord) & Buf & Head & Pub & D & N & Cap).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n data) /\ (forall a,w2n data<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_above_cursor v z data child parent kind msg ret Cv (ex_intro _ fp (ex_intro _ sp (conj Fp(conj Sp Ord)))) (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as((ptr & Cur & Gap) & Keep).
change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord saved)) in CurSaved.
rewrite Cur in CurSaved;injection CurSaved as <-.
exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|split;[lia|split;[exact Cells|]]]]].
assert(Fields:gas_cell z child 88=panSem.Word l /\ gas_cell z l 0=panSem.Word data /\
gas_cell z l 8=panSem.Word(n2w 0) /\ gas_cell z l 16=panSem.Word(n2w 4)).
{ pose proof(proj1 Cells)as Room;unfold gas_cell in *.
rewrite !Keep by(rewrite frame_slot_offset by lia;lia);auto. }
split.
- exists l,data;split.
+ destruct EndOrder as(lo & cursor & L & S & O).
exists lo,cursor;split;[exact L|split;[exact S|lia]].
+ exact(conj Buf(conj Head Fields)).
- change(forall header buffer,gas_cell z child 88=panSem.Word header ->
gas_cell z header 0=panSem.Word buffer ->w2n ptr+104<=w2n buffer).
destruct Fields as(H & B & _);intros header buffer PubHeader PubBuffer.
rewrite H in PubHeader;injection PubHeader as <-.
rewrite B in PubBuffer;injection PubBuffer as <-;exact Gap.
Qed.

Theorem frame_open_publishes_logs {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\
handler_frame_cells child /\fresh_frame_logs t child.
Proof.
intros M Parent Cont Kind Msg Run.
destruct(frame_open_places_fresh_log_buffer s t parent kind msg ret M Parent Cont Kind Msg Run)
as(child & rec & Value & Active & Current & Gap & Cells & Logs & _).
exists child,rec;exact(conj Value(conj Active(conj Current(conj Gap(conj Cells Logs))))).
Qed.
End QF7.

Module QbcH.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import QpW QoN.
Local Opaque evaluate.
Import Qcl Qow QaR Qcn Qau QeV Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbK Qbt Qan Qa4.
Import QeB Qr4 Qow Qcl Qyv QmZ.
Import Qox QSG QFQ.
Import QaC Qc6 QhI Qca QF7 QaG QMn QbM QbS QUU.
Definition empty_collection (child:word 64)(field:N)(handle:word 64)(count:N):heap_assertion:=
separating_conjunction (word_points_to (child+n2w field)%w (panSem.Word handle))
(word_points_to (handle+n2w count)%w (panSem.Word(n2w 0))).
End QbcH.

Module QakK.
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
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY.

Import Qc7 QbD QhV QaC.
Import QbK5 QbK6 QJ Qaa.
Import Qaq QZ Qdk QaG QbcH QFe.
Lemma below_refund parent a:w2n parent+280<=dimword 64 ->w2n a<w2n parent ->outside_refund parent a.
Proof. intros P Low i [<-|[<-|[<-|[<-|[]]]]] Eq;subst a;rewrite frame_slot_offset in Low by lia;lia. Qed.
Lemma collection_below_parent child field handle count parent:field<280 ->w2n handle+count<w2n child ->
w2n child+280<=w2n parent ->w2n parent+280<=dimword 64 ->
disjoint_cells(cells(empty_collection child field handle count))(fun a=>~outside_refund parent a).
Proof.
intros Fd H Kid P a [A|A] Alias;apply Alias,below_refund;[exact P| |exact P|].
- change(a=(child+n2w field)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
- change(a=(handle+n2w count)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
Qed.
End QakK.

Module Qtr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QQ Qab Qcvh QcX QwQ Qbz QjJ Qfc Qaq QhI QY QU QUU Qbf8 QaOQ.
Open Scope N_scope.
Import Qrh Qeg QmE QOw.
Import QSk Qrm QbD QaZ Qt9 Qat Qaa Qa1.
Import QakK Qnz QbcH QaG QFe Qc7 Qca Qaj QU QaM Qcm Qah QbS QbM.
Definition parent_result_bank {F}(s:state 64 F) parent prev tail:=
exists base sp cap,gas_cell s parent 8=panSem.Word base /\gas_cell s parent 16=panSem.Word sp /\
gas_cell s parent 232=panSem.Word cap /\operand_region parent prev tail base (w2n cap) /\
w2n base+32*w2n cap<=w2n parent /\(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base).



Definition parent_push_fits {F}(s:state 64 F) parent:=
cell_nat s parent 16<cell_nat s parent 232 /\cell_nat s parent 232<=1024.
End Qtr.

Module QvY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QQ Qab Qcvh QcX QwQ Qbz QjJ Qfc Qaq QhI QY QU QUU Qbf8 QaOQ.
Open Scope N_scope.
Import Qrh Qeg QmE QOw.
Import QSk Qrm QbD QaZ Qt9 Qat Qaa Qa1.
Import QakK Qnz QbcH QaG QFe Qc7 Qca Qaj QU QaM Qcm Qah QbS QbM.
Import Qtr QbE Q67.
Definition suspended_bank_check (m:QFP.repair_memory) parent prev tail:=
let base:=load_table m parent 8 in let height:=w2n(load_table m parent 16) in
let cap:=w2n(load_table m parent 232) in let stop:=w2n base+32*cap in
stack_region_check parent prev tail base cap &&(height<?cap)&&(cap<=?1024)&&(stop<=?w2n parent) &&
((stop<=?w2n prev)||(w2n prev+104<=?w2n base)).
Lemma suspended_bank_exact {F}(s:state 64 F) parent prev tail:
suspended_bank_check(memory s)parent prev tail=true <->parent_result_bank s parent prev tail /\parent_push_fits s parent.
Proof.
unfold suspended_bank_check;rewrite !Bool.andb_true_iff,Bool.orb_true_iff,!N.leb_le,N.ltb_lt,stack_region_exact.
set(m:=memory s);set(base:=load_table m parent 8);set(sp:=load_table m parent 16);set(cap:=load_table m parent 232).
assert(B:gas_cell s parent 8=panSem.Word base)by apply loaded_word.
assert(H:gas_cell s parent 16=panSem.Word sp)by apply loaded_word.
assert(C:gas_cell s parent 232=panSem.Word cap)by apply loaded_word.
unfold parent_push_fits,cell_nat;rewrite H,C;cbn.
split.
- intros((((Bank & Room) & Limit) & Below) & Side);split;[exists base,sp,cap;auto 8|auto].
- intros((ptr & h & c & Ptr & Height & Capacity & Bank & Below & Side) & Room & Limit).
rewrite B in Ptr;injection Ptr as <-;rewrite H in Height;injection Height as <-;rewrite C in Capacity;injection Capacity as <-;auto 8.
Qed.
End QvY.

Module Qlm.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import Qag QU QQ QY QhI Qc7 Qbz Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Definition begin_generic:=function_body guestFn_generic_call.
Example begin_generic_shape:begin_generic=
Dec(strlit "empty") One (Var Global(strlit "evm_empty"))
(Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target)).
Proof. reflexivity. Qed.
End Qlm.

Module QXM.
Import Base Classical.
Import words.
Import panSem.
Import QY.
Open Scope N_scope.
Definition frame_field_word (m:word 64 ->word_lab 64)(p:word 64) i:=theWord(m(p+n2w i)%w).
Lemma frame_field_read {F}(s:state 64 F)p i:gas_cell s p i=panSem.Word(frame_field_word(memory s)p i).
Proof. unfold gas_cell,frame_field_word;destruct(memory s (p+n2w i)%w);reflexivity. Qed.
End QXM.

Module QbVU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QSj Qafq QtG QT QN QQ Qaq QY Qrm QeK Qa2F Qjf QhG Qa9 QaC QaU Qaj Qat QeC QhI QbD QXM Qao Qbz Qfc Qc7 QiK Qa8 QU QJ QbE Qtr QvY.
Open Scope N_scope.
Lemma operand_binding_preserves_bank {F}(s t:state 64 F) key f args ev cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
binding_reaches s t key f args ->forall off,off=8 \/off=232 ->gas_cell t ev off=gas_cell s ev off.
Proof.
intros Check M Fm Ev (vs & b & ls & sh & rv & z & Args & Look & Run & ->) off Field.
assert(Room:w2n ev+280<=dimword 64) by(destruct Fm as(_ & Hi & _);change(w2n ev+280<=2965299200) in Hi;change(dimword 64) with 18446744073709551616;lia).
unfold operand_binding_price in Check;destruct(bool_decide(f=strlit "stack_pop")) eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s)) in *;destruct(gas_cell en ev 16)as[sp]eqn:S.
assert(R:eval en(frame_slot 16)=Some(ValWord sp)) by(apply(frame_slot_read en ev 16 sp Ev);[apply(scalar_frame_access en ev 16 M Fm);lia|exact S]).
destruct(stack_pop_frame en z ev sp rv Ev R Run)as(_ & _ & Other).
change(memory z(ev+n2w off)%w=memory en(ev+n2w off)%w).
apply (Other (ev+n2w off)%w);intro Eq;apply(f_equal w2n)in Eq;rewrite !QZ.frame_slot_offset in Eq by lia;lia.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev rv (proj1 M) Ev ltac:(lia) Run)as(_ & Mem).
change(memory z(ev+n2w off)%w=memory s(ev+n2w off)%w).
apply(Mem (ev+n2w off)%w);left;destruct Field as[->| ->];rewrite frame_address by lia;lia.
Qed.
Theorem scanned_parent_bank {F} fuel p root(start s t:state 64 F) ev prev older ret tail n:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->stack_in_bounds s ev ->parent_result_bank s ev prev older ->reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\
memory t=memory last /\FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\stack_in_bounds u ev /\parent_result_bank u ev prev older /\cell_nat u ev 16+n=cell_nat s ev 16 /\cell_nat u ev 232=cell_nat s ev 232.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Stack Bank Site E.
Ltac unchanged_bank_scan S st last:=injection S as <- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[assumption|split;lia]]]]]].
- unchanged_bank_scan Scan s t.
- destruct p;try solve[unchanged_bank_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name) in *;set(rest:=q) in * end.
cbn [scan_message_operands] in Scan;destruct(operand_binding_price f) as[cost|] eqn:Price;[|unchanged_bank_scan Scan s t].
destruct(scan_message_operands k rest) as[q consumed] eqn:Next;injection Scan as <- <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & b & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call) as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u) in * end.
lazymatch type of Site with reached _ _ (DecCall ?key _ _ ?es _) _=>assert(Bind:binding_reaches s mid key f es) by(exists vs,b,ls,rt,val,z;auto) end.
destruct(operand_binding_height s mid _ f _ ev cost Price M Fm Ev Stack Bind) as(Em & Valid & H & Cap).
assert(Mid:mapped mid) by exact(mapped_preserved _ _ _ _ Call M).
assert(Bm:parent_result_bank mid ev prev older).
{ destruct Bank as(base & sp & cap & B & _ & C & Geo).
exists base,(frame_field_word(memory mid)ev 16),cap;split;[|split;[apply frame_field_read|split;[|exact Geo]]].
all:rewrite(operand_binding_preserves_bank s mid _ f _ ev cost Price M Fm Ev Bind) by auto;assumption. }
destruct(IH rest mid last q consumed Next Mid Fm Em Valid Bm At Body) as(u & finish & Path & R & Mem & Eu & Vu & Bu & Count & Same).
exists u,finish;split;[exact Path|split;[exact R|split;[rewrite End;exact Mem|split;[exact Eu|split;[exact Vu|split;[exact Bu|split;lia]]]]]].
Qed.
End QbVU.

Module Q5u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qafq QmK Qaf QaL Qbu Qb5 Qah Qcm Qf8 Qag QN QT QJ Qjf Qbo QgX QZ Qaq QaU QY QvY QbE.
Open Scope N_scope.
Import Qao Q4V QaF QaN QU Qlm QbVU Qrm Qtr QbD Qid QeC QP9 Quc Qax Qbc Qan QbK QaZ ProtectedGlobal QaW Qbo Qkk QkE QhH Qat Qb6.
Import asm.
Import panLang.
Import QLm Qan Qaj QP9.
Definition expansion_cost:=function_body guestFn_extend_memory_cost2.
Definition cost_readers:=Eval vm_compute in grow_preparation 12 [strlit "extend_memory_cost1"].
Definition cost_read:=member_name cost_readers.
Definition cost_slot (a e:exp 64):=match a with Op Add [Var Global k;Const w]=>bool_decide(k=strlit "ev")&&bool_decide(w=n2w 32)|_=>false end.
Lemma cost_slot_address a e:cost_slot a e=true ->a=gas_addr(strlit "ev")32.
Proof. intro Q;unfold cost_slot in Q;repeat first[discriminate Q|match type of Q with context[match ?x with _=>_ end]=>destruct x end].
apply andb_true_iff in Q as(K & W);apply bool_decide_spec in K,W;subst;reflexivity. Qed.
Example cost_readers_closed:forallb(excluded_entry any_store cost_read)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example expansion_cost_shape:
direct_writer_check cost_slot(fun _ _=>false)cost_read expansion_cost=true /\
scalar_store_scope any_store cost_read FEMPTY expansion_cost=true /\
keeps_key(strlit "ev")leaves_active expansion_cost=true.
Proof. vm_compute;auto. Qed.
End Q5u.

Module QmN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qafq QmK Qaf QaL Qbu Qb5 Qah Qcm Qf8 Qag QN QT QJ Qjf Qbo QgX QZ Qaq QaU QY QvY QbE.
Open Scope N_scope.
Definition operand_suffix op:=fst(message_operands op).
Definition setup_prefix op:=started_prefix(operand_suffix op).
Import Q5u Qaa Qa5 Qbs QQ Qao Q4V QaF QaN QU Qlm QbVU Qrm Qtr QbD Qid QeC QP9 Quc Qax Qbc Qan QbK QaZ ProtectedGlobal QaW Qbo Qkk QkE QhH Qat Qb6.
Definition setup_writers:=List.map strlit ["warm_address";"calculate_delegation_cost";"ext_code_of";"extend_memory"].
Definition setup_readers:=Eval vm_compute in grow_preparation 12 (List.map strlit ["is_warm_address";"add_sat";"sat_word";"calculate_message_call_gas"]).
Definition setup_reader:=member_name setup_readers.
Definition setup_call f:=setup_reader f ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2")||member_name setup_writers f.
Definition setup_checked op:=
direct_writer_check (slot_write [72;184])(fun _ _=>false)setup_call(setup_prefix op) &&
keeps_key(strlit "ev")leaves_active(setup_prefix op) &&checked_writes(setup_prefix op).


Example setup_reads_only:forallb(excluded_entry any_store setup_reader)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QmN.

Module Qfd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qax Qid Qfa QmN QN QT QJ QbK Qaf Qaj QU QgN Qan.
Open Scope N_scope.

Inductive account_table_field:=block_reads | transaction_reads | transaction_code | warm_addresses.
Definition table_source field:=match field with
|block_reads=>(strlit "bs",72,strlit "addr")
|transaction_reads=>(strlit "ts",8,strlit "addr")
|transaction_code=>(strlit "ts",40,strlit "k")
|warm_addresses=>(strlit "ev",168,strlit "addr") end.
Definition table_arguments field:list(exp 64):=let '(owner,offset,key):=table_source field in
[gas_load owner offset;Var Local key;Const(n2w 1)].
Definition matches_table field (args:list(exp 64)):=let '(owner,offset,key):=table_source field in
match args with
|[panLang.Load One(Op Add[Var Global g;Const i]);Var Local k;Const v] =>
bool_decide(g=owner)&&bool_decide(i=n2w offset)&&bool_decide(k=key)&&bool_decide(v=n2w 1)
|_=>false end.
Definition table_argument_check args:=existsb(fun f=>matches_table f args)[block_reads;transaction_reads;transaction_code;warm_addresses].
Lemma matched_arguments field args:matches_table field args=true ->args=table_arguments field.
Proof.
unfold matches_table,table_arguments;destruct(table_source field)as[[owner off] key].
intro Good;solve_mark_match Good;rewrite !Bool.andb_true_iff in Good;destruct Good as(((A & B) & C) & D);
apply bool_decide_spec in A,B,C,D;subst;reflexivity.
Qed.
Definition unknown_table_call(p:prog 64):=match p with
| Call _ f args | DecCall _ _ f args _ =>bool_decide(f=strlit "htab_set") && negb(table_argument_check args)
| _=>false end.






Example prepare_table_syntax:
forallb(excluded_entry unknown_table_call dispatch_member)(functions guestAst)=true /\
excludes_site unknown_table_call dispatch_member dispatch_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma identified_table_call p args:unknown_table_call p=false ->calls_here p(strlit "htab_set")args ->
exists field,args=table_arguments field.
Proof.
intros Check Here;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> ->];change(negb(table_argument_check args)=false)in Check;
apply Bool.negb_false_iff in Check;unfold table_argument_check in Check;
apply existsb_exists in Check as(field & _ & Same);exists field;exact(matched_arguments _ _ Same).
Qed.


Theorem prepare_table_call {F}(s u:state 64 F) p args:
code s=guest_table ->reached dispatch_body s p u ->
calls_here p(strlit "htab_set")args ->exists field,args=table_arguments field.
Proof.
intros Code At Call;apply(identified_table_call p args);[|exact Call].
exact(excluded_reach _ _ (proj1 prepare_table_syntax) _ _ _ _ Code (proj2 prepare_table_syntax) At).
Qed.
End Qfd.

Module Qcs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qfd Qaj QeN Qex QY QN QU QJ QT QXM Qhj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition field_table_entry {F}(en:state 64 F) field holder tab key:=
let '(global,offset,_) :=table_source field in
FLOOKUP(globals en)global=Some(ValWord holder) /\
memaddrs en(holder+n2w offset)%w /\gas_cell en holder offset=panSem.Word tab /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")(n2w 1).

Lemma table_field_loaded {F}(s:state 64 F) global off v:
eval s(gas_load global off)=Some v ->
exists h tab,FLOOKUP(globals s)global=Some(ValWord h) /\memaddrs s(h+n2w off)%w /\gas_cell s h off=panSem.Word tab /\v=ValWord tab.
Proof.
intro Read.
assert(H:exists h,FLOOKUP(globals s)global=Some(ValWord h)).
{ unfold gas_load,gas_addr in Read;cbn[eval extra.OPT_MMAP]in Read;
destruct(FLOOKUP(globals s)global)as[[[h]| | ]|]eqn:G;try discriminate Read;eexists;reflexivity. }
destruct H as(h & G);pose proof(gas_address_eval s global h off G)as Addr.
destruct(classical_dec(memaddrs s(h+n2w off)%w))as[Accessible|Out].
2:{ unfold gas_load in Read;rewrite(inaccessible_slot s _ _ Addr Out)in Read;discriminate. }
destruct(memory s(h+n2w off)%w)as[tab]eqn:T.
pose proof(read_stored_scalar s _ _ _ Addr Accessible T)as V.
change(eval s(gas_load global off)=Some(ValWord tab))in V;rewrite Read in V;injection V as ->.
exists h,tab;auto 8.
Qed.

Theorem account_setter_entry {F}(s:state 64 F) field b ls rt:
code s=guest_table ->QJ.entry_call s(strlit "htab_set")(table_arguments field)b ls rt ->
b=function_body guestFn_htab_set /\exists holder tab key,field_table_entry(set_locals ls(dec_clock s))field holder tab key /\
let '(_,_,name):=table_source field in has_word s name key.
Proof.
intros Code (vs & Args & Look & _).
unfold table_arguments in Args;unfold field_table_entry;destruct(table_source field)as[[g off] name].
change(extra.OPT_MMAP(eval s)[gas_load g off;Var Local name;Const(n2w 1)]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;destruct(eval s(gas_load g off))as[v|]eqn:V;[|discriminate Args].
destruct(table_field_loaded s g off v V)as(h & tab & G & Dom & Cell & ->).
change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args.
destruct(FLOOKUP(locals s)name)as[key|]eqn:K;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite Code,Fn in Look.
destruct(_ && _)%bool eqn:Check in Look;[|discriminate Look].
injection Look as <- <- <-.
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? ? ? ? T More];subst;inversion More as[|? ? ? ? KeyType Tail];subst.
destruct key as[[key]| |];try discriminate KeyType.
split;[reflexivity|exists h,tab,key;repeat split;assumption ||reflexivity].
Qed.
End Qcs.

Module QqC.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.

Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import Qpd.
Import QsT QagO.
Import Qcs Qfd QmH Qe9 QcU QeQ Qi8 Qad QcF Qm2 QwK Qax QOD Qid QJ QeN Qag QbK Qa4 Qbo Qaa.
Import Parameters.
Definition setter_raises(p:prog 64):=match p with panLang.Raise tag _=>bool_decide(tag=strlit "EvmErr")|_=>false end.
Definition setter_members:=Eval vm_compute in grow_preparation 12 [strlit "htab_set"].
Definition setter_member f:=existsb(fun g=>bool_decide(f=g))setter_members.
Example setter_exception_check:forallb(excluded_entry setter_raises setter_member)(functions guestAst)=true /\
excludes_site setter_raises setter_member(function_body guestFn_htab_set)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma setter_completed_return {F}(s t:state 64 F) r:code s=guest_table ->
evaluate(function_body guestFn_htab_set,s)=(r,t) ->finish_or_error r ->exists v,r=Some(panSem.Return v).
Proof.
intros C Run Fin;destruct r as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Fin;subst tag.
destruct(exception_origin (strlit "EvmErr") err _ _ Run)as(label & e & u & At & -> & _).
pose proof(excluded_reach _ _ (proj1 setter_exception_check) _ _ _ _ C (proj2 setter_exception_check) At)as Bad;discriminate Bad.
Qed.
End QqC.

Module QrU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmT Qqf QgN Qax QnN QqV Qan QbR Qe6 QeU Qad Qaf QbK Qcv.
Import QT Qbm QU QhN QgY.
Open Scope N_scope.
Local Opaque evaluate.
Definition decode_args:list(exp 64):=[RField 1(Var Local(strlit "leaf"));RField 2(Var Local(strlit "leaf"));Var Local(strlit "a")].
Definition decode_call:=Call(Some(None,None))(strlit "decode_account_from_leaf")decode_args.
Definition decode_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "decode_account_from_leaf")|_=>false end.
Definition decode_tail:prog 64:=panLang.Return(Var Local(strlit "a")).
Definition decode_seq:=Seq decode_call decode_tail.
Definition decode_bind:=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]decode_seq.
Definition decode_seq_mark(p:prog 64):=match p with Seq a _=>decode_site a|_=>false end.
Definition decode_bind_mark(p:prog 64):=match p with DecCall _ _ _ _ b=>decode_seq_mark b|_=>false end.
Example decode_sources:sole_parent decode_site decode_seq /\sole_parent decode_seq_mark decode_bind.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example decode_alloc_sources:forallb(excluded_entry decode_bind_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry decode_bind_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque decode_tail.
Lemma account_decode_destination {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start decode_call s ->exists dst,has_word s(strlit "a")dst /\w2n dst+56<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M) as C.
destruct(recover_sole_parent _ _ _ _ _ (proj1 decode_sources) C At eq_refl)as(mid & Visit & Edge).
change(child_run (Seq decode_call decode_tail) mid decode_call s) in Edge;inversion Edge;subst.
destruct(recover_sole_parent _ _ _ _ _ (proj2 decode_sources) C Visit eq_refl)as(en & Alloc & Step).
pose proof(source_selected_heap decode_bind_mark (proj1 decode_alloc_sources) (proj2 decode_alloc_sources)
eq_refl eq_refl eq_refl start en decode_bind M Base eq_refl Alloc) as(hp & Pointer & Lo & Hi & Align).
unfold decode_bind in Step;inversion Step;subst;
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(path_code _ _ C _ _ Alloc),alloc_lookup_fields in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 56) v (path_code _ _ C _ _ Alloc) eq_refl H) as(dst & Old & Space & End & -> & _) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst)) in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 56:word 64)) with 56 in Space;change(w2n heap_limit) with scratchStart in End;lia.
Qed.

Theorem reached_decode_output {F}(start s:state 64 F) p args b ls rt:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
exists dst,has_word(set_locals ls(dec_clock s))(strlit "acct_out")dst /\ w2n dst+56<=scratchStart.
Proof.
intros M Base At Here Enter.
assert(Mark:decode_site p=true) by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) At Mark)as ->.
destruct(account_decode_destination start s M Base At)as(dst & A & End).
cbn[calls_here]in Here;destruct Here as[_ <-].
destruct Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(function_body guestFn_decode_account_from_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(path_code _ _ (proj1 M) _ _ At),Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a"))) with (FLOOKUP(locals s)(strlit "a")) in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite <-Vals in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
exists dst;split;[|exact End].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal (fun opt=>match opt with Some (_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end)) in Lookup.
symmetry;exact Lookup.
Qed.
End QrU.

Module Qvj.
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
Import QT QU QaI QaU QN QbQ Qa9 QoY Qnj QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import QbK Qbo QlJ QJ Qbc.
Import Q9g.
Import QbmD QaM.
Definition zero_lane byte k:prog 64:=if byte:bool then StoreByte (copy_address k) (Const(n2w 0)) else Store (copy_address k) (Const(n2w 0)).
Inductive zero_block (d:N):prog 64->Prop:=
| zero_advance:zero_block d (Assign Local (strlit "i") (increment (strlit "i") (n2w d)))
| zero_write byte k tail:k<d -> zero_block d tail -> zero_block d (Seq(zero_lane byte k) tail).
Ltac check_zero_block:=first [apply zero_advance|
lazymatch goal with |-zero_block _ (Seq (StoreByte (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (zero_write _ true k)
| |-zero_block _ (Seq (StoreByte _ _) _)=>apply (zero_write _ true 0)
| |-zero_block _ (Seq (Store (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (zero_write _ false k)
| |-zero_block _ (Seq (Store _ _) _)=>apply (zero_write _ false 0) end;[lia|check_zero_block]].
Theorem reached_zero_block {F} d p:zero_block d p ->forall(s:state 64 F) dst x size addr,
has_word s(strlit "dst")dst ->has_word s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> w2n dst+size<=w2n addr ->all_writes_safe addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply safe_simple_write;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(copy_address_eval s dst x k D X) as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by(rewrite frame_slot_offset by lia;lia).
apply safe_write_seq.
+ apply safe_simple_write;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn [zero_lane single_write_safe].
* intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8) in Eq;lia.
* intros v val V Read;rewrite A in V;injection V as <-.
injection Read as <-.
split;[intro Eq;apply(f_equal w2n) in Eq;lia|exact Logic.I].
+ intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(byte_write_range _ _ _ _ _ _ _ A Inside Put))|exact(proj1(store_keeps_bindings _ _ _ _ Put))]. }
apply(IHzero_block u dst x size addr);try assumption;unfold has_word;rewrite L;assumption.
Qed.

Definition bounded_prefix {F} dst size addr p:=
(forall s t:state 64 F,copy_cursor s dst size ->evaluate(p,s)=(None,t) ->copy_cursor t dst size) /\
(forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr p s).
Import Qdb.
Lemma zero_keeps_slot {F} d p:zero_block d p ->store_body p=true ->@keeps_slot F (strlit "dst")p.
Proof.
induction 1;intro Ordinary.
- apply framed_sound;reflexivity.
- intros s t r E Flow;pose proof(stores_finish _ s Ordinary)as Done;rewrite E in Done.
destruct r as[[| | | | | | ]|];try contradiction.
destruct(seq_done _ _ _ _ E)as(u & Put & Tail).
assert(L:locals u=locals s) by(destruct byte;[exact(store_byte_locals _ _ _ _ Put)|exact(proj1(store_keeps_bindings _ _ _ _ Put))]).
rewrite <-(L);apply(IHzero_block ltac:(destruct byte;exact Ordinary) u t None Tail Logic.I).
Qed.
Lemma zero_loop_footprint {F} dst size addr full d p:
zero_block d p ->chunk_checked(strlit "i")(strlit "n")d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->w2n dst+size<=w2n addr ->
@bounded_prefix F dst size addr (While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Check Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ intros s t (x & Bound & Cur & D) E.
pose proof(chunk_segment (strlit "i")(strlit "n")x size d full p Bound Pos Fits Unit Check s Cur) as End.
rewrite E in End;exists(chunk_end x size d);split;[apply chunk_end_le,Bound|split;[exact(proj2 End eq_refl)|]].
unfold has_word;rewrite(while_keeps_slot _ _ _ (zero_keeps_slot d p Shape Ordinary) s t None E Logic.I);exact D. }
intros s (x & Bound & Cur & D);remember(size-x) as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH] using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(chunk_guard_eval s _ _ d full x size Cur Bound Fits Unit) as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(reached_zero_block d _ Shape (dec_clock s) dst x size addr D (proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid)) by(destruct A as[->| ->];[exact B|pose proof(stores_finish p (dec_clock s) Ordinary) as Bad;rewrite B in Bad;contradiction]) end.
assert(Next:x+d<=size) by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as NI;rewrite Done in NI;cbn [effect_post] in NI;rewrite word_add_n2w in NI.
pose proof(counter_effect_sound _ _ _ Out (dec_clock s) _ D) as ND;rewrite Done in ND;cbn [effect_post] in ND;rewrite(proj1 WORD_ADD_0) in ND.
pose proof(counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as NN;rewrite Done in NN;cbn [effect_post] in NN;rewrite(proj1 WORD_ADD_0) in NN.
exact(IH(size-(x+d)) ltac:(lia) (x+d) eq_refl u Next (conj NI NN) ND _ _ More).
Qed.

Lemma bounded_seq {F} dst size addr p q:@bounded_prefix F dst size addr p ->
@bounded_prefix F dst size addr q ->@bounded_prefix F dst size addr(Seq p q).
Proof.
intros(L & A)(R & B);split.
- intros s t C E;destruct(seq_done _ _ _ _ E)as(u & U & T);exact(R u t (L s u C U) T).
- intros s C;apply safe_write_seq;[exact(A s C)|intros u U;exact(B u (L s u C U))].
Qed.
Lemma bounded_if {F} dst size addr g p:@bounded_prefix F dst size addr p ->@bounded_prefix F dst size addr(If g p Skip).
Proof.
intros(L & A);split.
- intros s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exact(L s t C E)|rewrite evaluate_eqn in E;injection E as <-;exact C].
- intros s C;apply safe_write_if;[exact(A s C)|apply safe_simple_write;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma bounded_tail {F} dst size addr p q:@bounded_prefix F dst size addr p ->
(forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr q s) ->
forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr(Seq p q)s.
Proof. intros(L & A) R s Cur;apply safe_write_seq;[exact(A s Cur)|intros u E;exact(R u (L s u Cur E))]. Qed.
Theorem memzero_reached_writes {F}(s:state 64 F) dst size addr:
has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=w2n addr ->table_writes_separate(function_body guestFn_memzero)s addr.
Proof.
intros D Nw Fits Beyond;assert(Room:w2n dst+size<=dimword 64) by(pose proof(w2n_lt addr);lia).
apply writes_safe_separate;intros q t At;destruct(reach_first _ _ _ _ At) as [(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with (scan_program (strlit "i")(strlit "n") zero_parts) in Edge end.
unfold scan_program in Edge;inversion Edge;subst.
match goal with H:eval s (Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(C:copy_cursor en dst size) by(exists 0;split;[lia|];unfold cursor,en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,copy_cursor st dst size ->all_writes_safe addr cmd st) by exact(Safe en C q t More) end.
apply(bounded_tail dst size addr).
2:{ apply bounded_tail;[|apply bounded_tail;[|intros st _;apply safe_simple_write;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first [apply(zero_loop_footprint dst size addr true 8)|apply(zero_loop_footprint dst size addr false 1)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte zero_parts recover_scan guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply bounded_if,bounded_seq.
all:first [apply(zero_loop_footprint dst size addr true 32)|apply(zero_loop_footprint dst size addr true 8)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte zero_parts recover_scan guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qvj.

Module Qsw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmT Qqf QgN Qax QnN QqV Qan QbR Qe6 QeU Qad Qaf QbK Qcv.
Import QT Qbm QU QhN QgY.
Open Scope N_scope.
Local Opaque evaluate.
Import QrU Qvj QzK Qzq Qid Qbc Qau QaU Qnk Qdk Qbo Qao QaI QaM QaG.
Import asm.
Import lemmas.
Import panLang.
Definition account_output_key:=strlit "acct_out".
Definition decoder_body:=function_body guestFn_decode_account_from_leaf.
Definition account_field (offset:N):exp 64:=Op Add [Var Local account_output_key;Const(n2w offset)].
Definition clear_balance_args:=[account_field 8;Const(n2w 32)].
Definition clear_balance:prog 64:=Call(Some(None,None))(strlit "memzero")clear_balance_args.
Definition account_output_site(p:prog 64):=match p with
|Store(Op Add [Var Local k;Const _]) _=>bool_decide(k=account_output_key)
|Call _ f [Op Add [Var Local k;Const _];Const _]=>bool_decide(k=account_output_key)&&bool_decide(f=strlit "memzero")
|_=>false end.
Definition decode_children:=Eval vm_compute in grow_preparation 12(source_callees decoder_body).
Definition decode_child f:=existsb(fun g=>bool_decide(f=g))decode_children.
Example decode_output_sites:forallb(excluded_entry account_output_site decode_child)(functions guestAst)=true /\
local_path_check account_output_key decode_child account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition caught_item:=catch_rlp_code 20 (strlit "it")(strlit "rlp_decode_fully")[Var Local(strlit "p");Var Local(strlit "n")].
Example caught_excludes_output:excludes_site account_output_site decode_child caught_item=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque account_tail guest_table.
Lemma normal_caught_output {F}(s u:state 64 F):code s=guest_table -> evaluate(caught_item,s)=(None,u) ->
FLOOKUP(locals u)account_output_key=FLOOKUP(locals s)account_output_key.
Proof.
intros C E;unfold caught_item,catch_rlp_code in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
rewrite C in E;destruct(lookup_code _ _ _)as[[pc [ls sh]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:R;[destruct r|];try discriminate E.
- destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E].
injection E as <-;unfold account_output_key;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E].
exfalso;eapply mpt_fail_cannot_finish;[|exact E|exact Logic.I];exact(eq_trans(evaluate_code_invariant _ _ _ _ R) C).
Qed.
Lemma descend_output_decl {F} name sh e body(s u:state 64 F) q:
reached(Dec name sh e body)s q u ->account_output_site q=true ->
exists v,reached body (set_var name v s) q u.
Proof.
intros At Mark;destruct(reach_first _ _ _ _ At)as[(<- & _)|(p & en & Edge & More)];[discriminate|].
inversion Edge;subst;eauto.
Qed.
Theorem decoder_output_local {F}(s u:state 64 F) q:
code s=guest_table ->reached decoder_body s q u ->account_output_site q=true ->
FLOOKUP(locals u)account_output_key=FLOOKUP(locals s)account_output_key.
Proof.
intros C At Mark;unfold decoder_body in At.
destruct(descend_output_decl _ _ _ _ _ _ _ At Mark)as(it & A).
destruct(descend_output_decl _ _ _ _ _ _ _ A Mark)as(e & B).
set(en:=set_var(strlit "e")e(set_var(strlit "it")it s)) in *.
change(reached(Seq caught_item account_tail)en q u)in B.
destruct(reach_first _ _ _ _ B)as[(<- & _)|(p & z & Edge & More)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 decode_output_sites) _ en _ _ C caught_excludes_output More);congruence.
- lazymatch goal with E:evaluate(_,_)=_ |- _=>rename E into Prefix end.
rewrite(checked_local_at_site _ _ _ account_tail z (proj1 decode_output_sites) (eq_trans(evaluate_code_invariant _ _ _ _ Prefix) C)
(proj2 decode_output_sites) _ _ More Mark),(normal_caught_output en z C Prefix).
unfold en,account_output_key;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qsw.

Module QapI.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QRr Qjj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qnb.
Import Qqr QjC QjD QxC.
Lemma avoids_caught_call {F} f args dst catch key h:
(catch=strlit "EvmErr" \/@callee_avoids F f) ->@avoids_evm_error F h ->
@avoids_evm_error F (panLang.Call(Some(dst,Some(catch,(key,h))))f args).
Proof.
intros Allowed Safe s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _) in E;[discriminate E|];destruct dst as[[vk name]|];try discriminate E;destruct(is_valid_value _ _ _ _) in E;discriminate E.
- destruct(bool_decide(tag=catch)) eqn:Tag in E.
+ destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exact(Safe (set_var key exn(set_locals(locals s)z)) _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E).
+ injection E as -> -> _;destruct Allowed as[->|Fn];[discriminate Tag|rewrite C in L;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C B)].
Qed.
Fixpoint caught_error_free (allow:mlstring->bool)(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>caught_error_free allow a && caught_error_free allow b
|Dec _ _ _ b|While _ b=>caught_error_free allow b
|DecCall _ _ f _ b=>allow f && caught_error_free allow b
|panLang.Call(Some(_,Some(tag,(_,h)))) f _=>(bool_decide(tag=strlit "EvmErr") || allow f) && caught_error_free allow h
|_=>evm_error_free allow p end.
Lemma caught_error_free_sound {F} allow:(forall f,allow f=true ->@callee_avoids F f) ->
forall p,caught_error_free allow p=true ->@avoids_evm_error F p.
Proof.
intros Env;fix IH 1;intro p;destruct p;intro Q;try solve[exact(evm_error_free_sound allow Env _ Q)].
all:cbn [caught_error_free] in Q.
all:try solve[apply avoids_dec,IH,Q|apply avoids_loop,IH,Q].
all:try solve[apply andb_true_iff in Q as[A B];apply avoids_seq;apply IH;assumption|apply andb_true_iff in Q as[A B];apply avoids_branch;apply IH;assumption|apply andb_true_iff in Q as[A B];apply avoids_bound;[apply Env,A|apply IH,B]].
destruct o as[[dst [[tag[key h]]|]]|];try solve[apply(evm_error_free_sound allow Env);exact Q].
apply andb_true_iff in Q as[Either Body];apply avoids_caught_call.
- apply orb_true_iff in Either as[T|A];[left;exact(proj1(bool_decide_spec _) T)|right;exact(Env _ A)].
- exact(IH h Body).
Qed.
Fixpoint safe_caught_callee (fuel:nat)(name:mlstring):bool:=match fuel with O=>false|S k=>match FLOOKUP guest_table name with Some(_,(p,_))=>caught_error_free(safe_caught_callee k)p|None=>false end end.
Lemma safe_caught_callee_sound {F} k f:safe_caught_callee k f=true ->@callee_avoids F f.
Proof.
revert f;induction k as[|k IH];intros f Q;[discriminate Q|].
cbn [safe_caught_callee] in Q;intros vs p ls rt L;unfold lookup_code in L;destruct(FLOOKUP guest_table f) as[[ps[b sh]]|] eqn:Fn;[|discriminate Q].
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L];exact(caught_error_free_sound _ (fun f=>IH f) b Q).
Qed.
End QapI.

Module QbGG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmT Qqf QgN Qax QnN QqV Qan QbR Qe6 QeU Qad Qaf QbK Qcv.
Import QT Qbm QU QhN QgY.
Open Scope N_scope.
Local Opaque evaluate.
Import QaG QpG QaFg Qau QG4 Q2l QgQ QcD Qa4 QjC Qqr Qnb QapI Qbt Qay.
Definition decoder_rlp_names:=List.map strlit ["rlp_decode_fully";"rlp_item";"rlp_list_to_slices"].
Example decoder_rlp_errors:forallb(safe_caught_callee 15)decoder_rlp_names=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decoder_rlp_result {F}(s t:state 64 F) f args b ls sh r hp fp sp:
List.In f decoder_rlp_names ->mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\unchanged_above s t(w2n sp).
Proof.
intros In M Ptr Ord (vs & Args & L & Tick) Run Flow;rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;
exact(safe_caught_callee_sound 15 _ ((proj1(forallb_forall _ _))decoder_rlp_errors _ In) _ _ _ _ L en t ex (proj1 M) Run). }
assert(F0:QpG.framed en en hp fp sp) by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;[split;[reflexivity|split;[reflexivity|intros;reflexivity]]|intros a Bound;reflexivity]]]]).
destruct In as[<-|[<-|[<-|[]]]].
- destruct(full_framed vs b ls sh L en en t hp fp sp v F0 Run)as(_ & O & P & _ & Hi);exists hp;auto.
- destruct(item_framed vs b ls sh L en en t hp fp sp v F0 Run)as(_ & O & P & _ & Hi);exists hp;auto.
- assert(Fn:FLOOKUP guest_table(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by(vm_compute;reflexivity).
assert(Ls:lookup_code(code s)(strlit "rlp_list_to_slices")vs=Some(b,(ls,sh))) by(rewrite(proj1 M);exact L).
pose proof(Qao.mapped_body s _ _ _ _ _ _ _ _ (proj1 M) Fn Ls)as ->.
destruct(bounded_slices_frame en t hp fp sp v M Ptr Ord Run)as(count & _ & _ & _ & P & O & _ & Hi);eexists;exact(conj P(conj O Hi)).
Qed.
End QbGG.

Module Qcjq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmT Qqf QgN Qax QnN QqV Qan QbR Qe6 QeU Qad Qaf QbK Qcv.
Import QT Qbm QU QhN QgY.
Open Scope N_scope.
Local Opaque evaluate.
Import QrU Qvj QzK Qzq Qid Qbc Qau QaU Qnk Qdk Qbo Qao QaI QaM QaG.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qvj Q9g.
Import Qsw QbGG QpG QapI Qqr QjC Qnb Qa4 QbC QaG Qay Qnk Qbt.
Example mpt_fail_safe:safe_caught_callee 4(strlit "mpt_fail")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Lemma fail_has_no_flow {F}(s t:state 64 F) args r:code s=guest_table ->
evaluate(Call(Some(None,None))(strlit "mpt_fail")args,s)=(r,t) ->launch_flow r ->False.
Proof.
intros C E Flow;destruct r as[[| | | |v|tag ex|evt]|];try contradiction;
try solve[exact(mpt_fail_cannot_finish _ _ _ _ C E Logic.I)].
change(tag=strlit "EvmErr")in Flow;subst tag.
exact(avoids_plain_call _ args None (safe_caught_callee_sound 4 _ mpt_fail_safe) s t ex C E).
Qed.
Lemma caught_item_result {F}(s t:state 64 F) hp fp sp r:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(caught_item,s)=(r,t) ->launch_flow r ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\QG4.unchanged_above s t(w2n sp).
Proof.
intros M Ptr Ord E Flow;pose proof(proj1 M)as C.
unfold caught_item,catch_rlp_code in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b [ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as <- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[|contradiction].
exact(decoder_rlp_result s z _ _ b ls sh _ hp fp sp (or_introl eq_refl) M Ptr Ord
(ex_intro _ vs (conj A(conj L Zero))) Body Logic.I).
- destruct(bool_decide _)in E.
+ destruct(FLOOKUP _ _)in E;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
exfalso;eapply fail_has_no_flow;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C).
+ injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(safe_caught_callee_sound 15 _
((proj1(forallb_forall _ _))decoder_rlp_errors _ (or_introl eq_refl)) _ _ _ _ L (set_locals ls(dec_clock s)) z _ C Body).
Qed.
End Qcjq.

Module QacN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmT Qqf QgN Qax QnN QqV Qan QbR Qe6 QeU Qad Qaf QbK Qcv.
Import QT Qbm QU QhN QgY.
Open Scope N_scope.
Local Opaque evaluate.
Import QrU Qvj QzK Qzq Qid Qbc Qau QaU Qnk Qdk Qbo Qao QaI QaM QaG.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qsw Qvj Q9g.
Example decoder_code:FLOOKUP guest_table(strlit "decode_account_from_leaf")=
Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(decoder_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma initialized_output_site {F}(start s u:state 64 F) p args b ls rt q:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
reached b(set_locals ls(dec_clock s))q u ->account_output_site q=true ->
exists dst,has_word u account_output_key dst /\w2n dst+56<=scratchStart.
Proof.
intros M Base At Here Enter Visit Mark;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(reached_decode_output start s p args b ls rt M Base At Here Enter)as(dst & Ptr & Fit).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
exists dst;split;[unfold has_word;rewrite(decoder_output_local (set_locals ls(dec_clock s)) u q C Visit Mark);exact Ptr|exact Fit].
Qed.
Lemma account_field_eval {F}(s:state 64 F) dst off:
has_word s account_output_key dst -> eval s(account_field off)=Some(ValWord(dst+n2w off)%w).
Proof.
intro Ptr;unfold account_field;cbn [eval extra.OPT_MMAP];rewrite Ptr.
change(Some(ValWord(dst+(n2w off+n2w 0))%w)=Some(ValWord(dst+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Local Opaque guest_table function_body.
Theorem decoder_clear_writes {F}(start s u:state 64 F) p args b ls rt body loc sh addr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
reached b(set_locals ls(dec_clock s))clear_balance u ->
QJ.entry_call u(strlit "memzero")clear_balance_args body loc sh ->
scratchStart<=w2n addr ->table_writes_separate body(set_locals loc(dec_clock u))addr.
Proof.
intros M Base At Here Enter Visit Clear Floor.
destruct(initialized_output_site _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit eq_refl)as(dst & Ptr & Fit).
destruct Clear as(vs & Args & Look & Tick).
cbn[clear_balance_args extra.OPT_MMAP]in Args;rewrite(account_field_eval u dst 8 Ptr) in Args;injection Args as <-.
assert(C:code u=guest_table) by exact(path_code b (set_locals ls(dec_clock s)) (path_code _ _ (proj1 M) _ _ At) _ _ Visit).
rewrite C in Look.
unfold lookup_code in Look.
rewrite memzero_lookup_region in Look.
lazymatch type of Look with (if ?guard then _ else _)=_=>destruct guard eqn:Ok end;[|discriminate Look].
injection Look as Program Locals Shape.
subst body loc sh.
apply(memzero_reached_writes _ (dst+n2w 8)%w 32 addr);try reflexivity.
rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;change scratchStart with 2952790016 in Fit;lia);lia.
Qed.
Theorem decoder_scalar_field_misses {F}(start s u:state 64 F) p args b ls rt off e addr dst (v:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
reached b(set_locals ls(dec_clock s))(Store(account_field off)e)u ->
off+8<=56 ->scratchStart<=w2n addr ->eval u(account_field off)=Some(ValWord dst) ->
misses_words addr dst(flatten(ValWord v)).
Proof.
intros M Base At Here Enter Visit Small Floor Read.
destruct(initialized_output_site _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit eq_refl)as(out & Ptr & Fit).
rewrite(account_field_eval u out off Ptr)in Read;injection Read as <-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by
(change(dimword 64) with 18446744073709551616;change scratchStart with 2952790016 in Fit;lia);lia.
Qed.
End QacN.

Module QaoQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmT Qqf QgN Qax QnN QqV Qan QbR Qe6 QeU Qad Qaf QbK Qcv.
Import QT Qbm QU QhN QgY.
Open Scope N_scope.
Local Opaque evaluate.
Import QrU Qvj QzK Qzq Qid Qbc Qau QaU Qnk Qdk Qbo Qao QaI QaM QaG.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qsw Qvj Q9g.
Import QbGG Qcjq QacN QeR Qce Qab QHA Qa4 Qbt QbC QlB Qjv Qbl Qag Qay.
Import panLang.
Definition field_offsets:list N:=[0;40;48].
Definition decoder_store_class(a e:exp 64):=
existsb(fun i=>bool_decide(a=account_field i))field_offsets ||
(bool_decide(a=Var Local(strlit "lp")) && scalar_rhs e).
Definition decoder_leaf(p:prog 64):=pure_statement p ||match p with
|Store a e=>decoder_store_class a e
|Call(Some(None,None)) f _=>bool_decide(f=strlit "mpt_fail") ||bool_decide(p=clear_balance)
|Call(Some(_,Some _)) _ _=>bool_decide(p=caught_item)
|_=>false end.
Definition decoder_rlp f:=existsb(fun g=>bool_decide(f=g))decoder_rlp_names.
Example decoder_plan:invariant_check decoder_leaf decoder_rlp decoder_body=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.


Definition decoder_record_sites {F}(en:state 64 F):=
(forall i e u v,List.In i field_offsets ->reached decoder_body en(Store(account_field i)e)u ->
eval u e=Some v ->exists w,v=ValWord w) /\
(forall e u dst,reached decoder_body en(Store(Var Local(strlit "lp"))e)u ->
eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n dst<scratchStart).
Lemma field_fits i:List.In i field_offsets ->i+8<=56.
Proof. intros[<-|[<-|[<-|[]]]];lia. Qed.
Import Qls QG4.
Definition decoder_entry_room {F}(u:state 64 F)(addr:word 64):=
exists hp fp sp, arena_pointers u hp fp sp /\ ordered_arenas hp fp sp /\ w2n sp<=w2n addr.
Lemma decoder_room_globals {F}(u z:state 64 F) addr: globals z=globals u ->
decoder_entry_room u addr ->decoder_entry_room z addr.
Proof.
intros G (hp & fp & sp & Ptr & Ord & Hi);exists hp,fp,sp;split;[|auto].
unfold arena_pointers in *;rewrite G;exact Ptr.
Qed.


Theorem decoder_entry_frame {F}(start s t:state 64 F) p args b ls rt r addr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
let en:=set_locals ls(dec_clock s) in scratchStart<=w2n addr ->
decoder_entry_room en addr ->decoder_record_sites en ->
evaluate(b,en)=(r,t) ->finish_or_error r -> memory t addr=memory s addr.
Proof.
intros M Base At Here Enter en Floor Arenas (Fields & Lane) Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(P:=fun u:state 64 F=>decoder_entry_room u addr /\ tracked_word addr(memory s addr)u).
assert(Same:forall u z,memory_globals z=memory_globals u ->P u ->P z).
{ intros u z E (Room & Cell);split.
- exact(decoder_room_globals u z addr (f_equal snd E) Room).
- exact(tracked_word_frame addr(memory s addr) u z E Cell). }
assert(Caught:preserves_phrase decoder_body en P caught_item).
{ intros u o z Visit Prior E Good.
destruct Prior as[(hp & fp & sp & Ptr & Ord & Hi) Cell].
destruct(caught_item_result u z hp fp sp o (path_mapped _ en _ _ Ms Visit) Ptr Ord E Good) as(next & Pz & Oz & Keep).
split;[exists next,fp,sp;auto|unfold tracked_word in *;rewrite(Keep addr Hi);exact Cell]. }
assert(Keep:preserves_phrase decoder_body en P decoder_body).
{ refine(invariant_check_sound decoder_body en P Same decoder_leaf decoder_rlp _ _ decoder_body decoder_plan).
- intros q Check;unfold decoder_leaf in Check;apply orb_true_iff in Check as[Pure|Action].
{ intros u o z Visit Prior E _;apply(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound F) _ Pure _ _ _ (path_code _ en C _ _ Visit) E) Prior). }
destruct q;try discriminate Action.
+ intros u o z Visit Prior E _.
assert(Sep:forall dst v,eval u e=Some(ValWord dst) ->eval u e0=Some v ->misses_words addr dst(flatten v)).
{ intros dst val D V;unfold decoder_store_class in Action;apply orb_true_iff in Action as[Fix|Dyn].
- apply existsb_exists in Fix as(i & In & Eq);apply bool_decide_spec in Eq;subst e.
destruct(Fields _ _ _ _ In Visit V)as(w & ->);exact(decoder_scalar_field_misses _ _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit(field_fits i In)Floor D).
- apply andb_true_iff in Dyn as[Eq Scalar];apply bool_decide_spec in Eq;subst e.
destruct(scalar_rhs_value e0 u val Scalar V)as(w & ->);split;[|exact Logic.I];intro Eq;subst dst;pose proof(Lane _ _ _ Visit D);lia. }
unfold P,tracked_word in *;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[[[dst]| | ]|]eqn:D in E;try solve[injection E as <- <-;exact Prior].
destruct(eval u e0)as[val|]eqn:V in E;[|injection E as <- <-;exact Prior].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|exact Prior].
split;[exact(proj1 Prior)|change(m addr=memory s addr)];rewrite(misses_words_sound _ _ _ _ _ _ (Sep dst val D V) Put);exact(proj2 Prior).
+ destruct o as[[[dst|][[tag [key h]]|]]|];try discriminate Action.
all:try solve[apply bool_decide_spec in Action;rewrite Action;exact Caught].
apply orb_true_iff in Action as[Fail|Clear].
* apply bool_decide_spec in Fail;subst;intros u o z Visit Prior E Good;exfalso;exact(fail_has_no_flow u z _ o (path_code _ en C _ _ Visit) E Good).
* apply bool_decide_spec in Clear;rewrite Clear.
refine(preserves_plain_call _ _ P Same None _ _ eq_refl _).
intros u body loc sh o z Visit Prior Call E _;pose proof(path_code _ en C _ _ Visit)as Cu.
pose proof(decoder_clear_writes _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit Call Floor)as W.
split.
{ pose proof Call as(vs' & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu memzero_lookup_region L)as ->.
exact(decoder_room_globals u z addr (memzero_keeps_globals (set_locals loc(dec_clock u)) z o Cu E) (proj1 Prior)). }
unfold tracked_word;rewrite(run_memory_cell body (set_locals loc(dec_clock u)) addr Cu W (_,_) (reached_root _ _)
(Qbo.checked_callee _ _ _ _ _ _ Cu Call) o z E);exact(proj2 Prior).
- intros q f xs Name Site u body loc sh o z Visit Prior Call E Good.
unfold decoder_rlp in Name;apply existsb_exists in Name as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
destruct Prior as[(hp & fp & sp & Ptr & Ord & Hi) Cell].
destruct(decoder_rlp_result u z f xs body loc sh o hp fp sp In (path_mapped _ en _ _ Ms Visit) Ptr Ord Call E Good) as(next & Pz & Oz & Keep).
split;[exists next,fp,sp;auto|unfold tracked_word in *;rewrite(Keep addr Hi);exact Cell]. }
assert(G:launch_flow r) by(destruct r as[[| | | |v|tag ex|evt]|];exact Flow ||contradiction).
exact(proj2(Keep en r t (reached_root _ _) (conj Arenas eq_refl) Run G)).
Qed.
End QaoQ.

Module QdaW.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaM Qax Qbc Qbq.
Import QlU QU Qbp.
Open Scope N_scope.
Import Qame.
Import Qsw QrU Qid Qzq.
Import words.
Import panProps.
Open Scope N_scope.
Definition local_field_site(p:prog 64):=match p with
|Store a (Var Global _)=>false
|Store a e=>account_output_site p
|_=>false end.
Definition local_field_scalar known e:=typed_scalar known e ||match e with
|RField i(Var Local k)=>bool_decide(i=1) &&match FLOOKUP known k with Some(Comb[One;One;One;One])=>true|_=>false end
|_=>false end.
Lemma local_field_scalar_sound {F} known e(s:state 64 F)v:lexical_state known s ->
local_field_scalar known e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env Q V;unfold local_field_scalar in Q;apply orb_true_iff in Q as[Scalar|Field];[exact(typed_scalar_sound _ _ _ _ Env Scalar V)|].
destruct e;try discriminate Field;destruct e;try discriminate Field;destruct v0;try discriminate Field.
apply andb_true_iff in Field as[Index Kind];apply bool_decide_spec in Index;subst n.
destruct(FLOOKUP known m)as[sh|]eqn:T;try discriminate Kind.
destruct sh as[|xs|];try discriminate Kind;do 4 (destruct xs as[|a xs];[discriminate Kind|destruct a;try discriminate Kind]);destruct xs;try discriminate Kind.
specialize(Env _ _ T);unfold slot_shape in Env;destruct(FLOOKUP(locals s)m)as[w|]eqn:At;try discriminate.
injection Env as Shape;destruct w as[w|xs|nm fs];try discriminate Shape.
destruct xs as[|a [|b [|c [|d [|h tl]]]]];try discriminate Shape.
cbn[shape_of list.MAP]in Shape;injection Shape as A B C D.
cbn[eval]in V;rewrite At in V;injection V as <-;apply shaped_one,B.
Qed.
Section Fields.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Fixpoint local_field_scope (known:lexical_env)(p:prog 64):bool:=match p with
|Seq a b=>shape_checked a && local_field_scope known a && local_field_scope known b
|If _ a b=>local_field_scope known a && local_field_scope known b
|Dec k sh _ b=>local_field_scope(known |+ (k,sh))b
|DecCall k sh f _ b=>allow f && local_field_scope(known |+ (k,sh))b
|Store a e=>negb(mark p) || local_field_scalar known e
|_=>excludes_site mark allow p end.
Local Opaque evaluate guest_table.
Theorem local_field_scope_sound {F} p:forall known,local_field_scope known p=true ->forall(s t:state 64 F) a e,
code s=guest_table ->lexical_state known s ->reached p s (Store a e)t ->mark(Store a e)=true ->
forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;
try solve[exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ C Q At);congruence];
destruct(reach_first _ _ _ _ At) as[(Eq & ->)|(a & u & Step & More)];try discriminate Eq;
cbn [local_field_scope] in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply child_code;eassumption|apply (lexical_extend _ st st);[exact Keys|reflexivity || (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(local_field_scalar_sound _ _ _ _ Keys Q E).
- inversion Step.
- destruct Q as((Shape & L) & R);inversion Step;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|eapply child_code;eassumption|eapply lexical_after;[exact Keys|exact Shape|eassumption|exact Logic.I]|exact More|exact W].
- destruct Q as(L & R);inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;
[eapply IHp1|eapply IHp2];eassumption.
- destruct Q as(Allowed & Ok);inversion Step;subst.
+ match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C H Allowed) as Safe end.
exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ (child_code _ _ _ _ C Step) Safe More);congruence.
+ eapply IHp;[exact Ok|eapply child_code;eassumption|eapply lexical_extend;[exact Keys|reflexivity || assumption]|exact More|exact W].
Qed.
End Fields.

Example local_field_plan:forallb(excluded_entry local_field_site decode_child)(functions guestAst)=true /\
local_field_scope local_field_site decode_child FEMPTY account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_local_field_scalar {F}(en u:state 64 F)a e v:
code en=guest_table ->reached decoder_body en (Store a e)u ->
local_field_site(Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C Visit Mark V;assert(Output:account_output_site(Store a e)=true).
{ unfold local_field_site in Mark;destruct e;try exact Mark;destruct v0;exact Mark || discriminate Mark. }
destruct(descend_output_decl _ _ _ _ _ _ _ Visit Output)as(it & A).
destruct(descend_output_decl _ _ _ _ _ _ _ A Output)as(err & B).
set(st:=set_var(strlit "e")err(set_var(strlit "it")it en))in *.
change(reached(Seq caught_item account_tail)st(Store a e)u)in B.
destruct(reach_first _ _ _ _ B)as[(Bad & _)|(p & z & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 decode_output_sites) _ st _ _ C caught_excludes_output More);congruence.
- eapply(local_field_scope_sound local_field_site decode_child (proj1 local_field_plan) account_tail FEMPTY (proj2 local_field_plan) z u a e).
+ eapply eq_trans;[eapply evaluate_code_invariant;eassumption|exact C].
+ intros k sh Bad;discriminate Bad.
+ exact More.
+ exact Mark.
+ exact V.
Qed.
End QdaW.

Module QpL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmT Qqf QgN Qax QnN QqV Qan QbR Qe6 QeU Qad Qaf QbK Qcv.
Import QT Qbm QU QhN QgY.
Open Scope N_scope.
Local Opaque evaluate.
Import QrU Qvj QzK Qzq Qid Qbc Qau QaU Qnk Qdk Qbo Qao QaI QaM QaG.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qsw Qvj Q9g.
Import QdaW QacN QbS.
Import SourceSemantics.
Definition root_constants:=List.map strlit ["empty_trie_root";"empty_code_hash"].
Definition other_field_global(p:prog 64):=match p with Store a (Var Global k)=>
account_output_site p && negb(existsb(fun g=>bool_decide(k=g))root_constants)
|_=>false end.
Example decoder_field_globals:forallb(excluded_entry other_field_global decode_child)(functions guestAst)=true /\
excludes_site other_field_global decode_child decoder_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma field_source_cases a e:account_output_site(Store a e)=true ->
local_field_site(Store a e)=true \/exists key,e=Var Global key.
Proof. intros H;destruct e;try(left;exact H);destruct v;[left;exact H|right;eauto]. Qed.
Lemma installed_root_constants input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
forall key,List.In key root_constants ->global_word(set_clock k s0)key.
Proof.
intros D key In;change(global_word s0 key);eapply(install_word key guestAst _ s0 false);
[discriminate|exact D|destruct In as[<-|[<-|[]]];vm_compute;reflexivity].
Qed.
Theorem initialized_decoder_field_width {F}(start s u:state 64 F) p xs b ls rt off e val:
code start=guest_table ->(forall key,List.In key root_constants ->global_word start key) ->
reached QG.entry_call start p s ->calls_here p(strlit "decode_account_from_leaf")xs ->
QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
reached b(set_locals ls(dec_clock s))(Store(account_field off)e)u ->
eval u e=Some val ->exists w,val=ValWord w.
Proof.
intros C Constants At Here Enter Visit Read;pose proof(path_code _ _ C _ _ At)as Cs.
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(field_source_cases (account_field off)e eq_refl)as[Local|(key & ->)].
- exact(reached_local_field_scalar en u _ _ _ Cs Visit Local Read).
- pose proof(excluded_reach _ _ (proj1 decoder_field_globals) decoder_body en _ _ Cs (proj2 decoder_field_globals) Visit)as K.
change(negb(existsb(fun g=>bool_decide(key=g))root_constants)=false)in K.
apply Bool.negb_false_iff,existsb_exists in K as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
assert(Body:reached QG.entry_call start decoder_body en).
{ eapply reached_child;[exact At|];destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(reached_global_word _ _ _ _ key(reached_trans _ _ _ _ _ _ Body Visit)(Constants key In))as(w & W).
change(FLOOKUP(globals u)key=Some val)in Read;rewrite W in Read;injection Read as <-;eauto.
Qed.
End QpL.

Module Qamq.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import QpW QoN.
Local Opaque evaluate.
Import Qcl Qow QaR Qcn Qau QeV Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbK Qbt Qan Qa4.
Import QeB Qr4 Qow QbS Qcl Qyv QmZ.
Import Qox Qbm QgN QEU Qc6 Qab.
Import QFQ.
Import QPx QcD Q1Z Qjv Q3R QeR Qt5 Qbl Qce Q8Z QbC Qaq QaC QaI Qk9 Qd2 Qca.
Import QhI QHg Q2z Qid Qax Qbc QaM Qbq.
Import QZ QnJ Q5b.
Import asm.
Import panLang.
Import Qfa QP9 QLm.
Import Parameters.
Import QlB.
Import Quc Qns Qpl Qaa.
Import QCe QCf.
Import QI4 Qbv QqD Qs4 QbS QhR Qak Qav.
Import SourceSemantics Parameters.
Import Q7F.
Import Qpq.
Import QC9 QmU.
Import QvJ QGu QGI Qoj.
Import QHA Qabs QaG.
Import Qsw.
Import Qag9 QaoQ QpL QacN.
Definition decoder_lane_room {F}(en:state 64 F):=forall e u dst,
reached decoder_body en(Store(Var Local(strlit "lp"))e)u ->
eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n dst<scratchStart.


Definition account_frames {F}(en:state 64 F)addr initial:=forall p f args,List.In f account_queries ->calls_here p f args ->
preserves_invocation dispatch_body en (tracked_word addr initial) p f args.
End Qamq.

Module Qa2H.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmT Qqf QgN Qax QnN QqV Qan QbR Qe6 QeU Qad Qaf QbK Qcv.
Import QT Qbm QU QhN QgY.
Open Scope N_scope.
Local Opaque evaluate.
Import QrU Qvj QzK Qzq Qid Qbc Qau QaU Qnk Qdk Qbo Qao QaI QaM QaG.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qvj Q9g.
Import Qsw QacN Qamq QzK Qid Qbq QeW.
Import asm.
Import panLang.
Definition lane_store(p:prog 64):=match p with Store(Var Local k)_=>bool_decide(k=strlit "lp")|_=>false end.
Example no_nested_lane:forallb(excluded_entry lane_store decode_child)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint decoder_suffix n (p:prog 64):option(prog 64):=match n with
|O=>Some p|S k=>match p with Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>decoder_suffix k q|_=>None end end.
Fixpoint only_suffix n (p:prog 64):bool:=match n with
|O=>true|S k=>match p with Seq a q=>excludes_site lane_store decode_child a &&only_suffix k q
|Dec _ _ _ q=>only_suffix k q|DecCall _ _ f _ q=>decode_child f &&only_suffix k q|_=>false end end.
Lemma reached_decoder_suffix {F} n:forall p cut(s u:state 64 F) q,
decoder_suffix n p=Some cut ->only_suffix n p=true ->code s=guest_table ->
reached p s q u ->lane_store q=true ->exists z,reached p s cut z /\reached cut z q u.
Proof.
induction n;intros p cut s u q Cut Check C At Mark.
- injection Cut as <-;exists s;split;[constructor|exact At].
- destruct p;try discriminate Cut;cbn[decoder_suffix]in Cut;cbn[only_suffix]in Check;
destruct(reach_first _ _ _ _ At)as[(<- & _)|(a & en & Edge & More)];try discriminate Mark.
all:assert(Ce:code en=guest_table) by exact(child_code _ _ _ _ C Edge).
all:assert(First:reached _ s a en) by exact(reached_child _ _ _ _ _ _ (reached_root _ _) Edge).
all:inversion Edge;subst.
all:try apply andb_true_iff in Check as[L R].
all:try solve[pose proof(excluded_reach _ _ no_nested_lane _ _ _ _ C L More);congruence].
all:try solve[match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ no_nested_lane _ _ _ _ _ _ C E L)as Off end;
pose proof(excluded_reach _ _ no_nested_lane _ _ _ _ Ce Off More);congruence].
all:destruct(IHn _ _ _ _ _ Cut ltac:(assumption) Ce More Mark)as(z & Path & Last);
exists z;split;[exact(reached_trans _ _ _ _ _ _ First Path)|exact Last].
Qed.
Definition balance_length:exp 64:=RField 2(Var Local(strlit "f1")).
Definition balance_guard:prog 64:=If(Cmp Lower(Const(n2w 32))balance_length)
(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w 22)])Skip.
Definition guard_header(p:prog 64):=match p with
|Seq (If(Cmp Lower(Const n)(RField _ (Var Local k))) _ _) _=>bool_decide(n=n2w 32)&&bool_decide(k=strlit "f1")
|_=>false end.
Definition guard_depth:=Eval vm_compute in List.find(fun n=>match decoder_suffix n decoder_body with
|Some p=>guard_header p|None=>false end)(List.seq 0 42).
Definition balance_prefix:=match guard_depth with Some n=>n|None=>O end.
Definition balance_region:=match decoder_suffix balance_prefix decoder_body with Some p=>p|_=>Skip end.
Definition after_balance_guard:=match balance_region with Seq _ tail=>tail|_=>Skip end.
Example guard_shape:decoder_suffix balance_prefix decoder_body=Some balance_region /\
only_suffix balance_prefix decoder_body=true /\balance_region=Seq balance_guard after_balance_guard /\
excludes_site lane_store decode_child balance_guard=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque balance_region after_balance_guard balance_guard.
Theorem lane_passed_guard {F}(en u:state 64 F) q:
code en=guest_table ->reached decoder_body en q u ->lane_store q=true ->
exists st z,reached decoder_body en balance_region st /\evaluate(balance_guard,st)=(None,z) /\
reached after_balance_guard z q u.
Proof.
intros C At Mark;destruct guard_shape as(Cut & Check & Shape & Outside).
destruct(reached_decoder_suffix balance_prefix _ _ _ _ _ Cut Check C At Mark)as(st & Region & Within).
pose proof(path_code _ _ C _ _ Region)as Cs.
rewrite Shape in Within.
destruct(reach_first (Seq balance_guard after_balance_guard) st q u Within)as[(Eq & _)|(a & z & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst.
- pose proof(excluded_reach _ _ no_nested_lane _ _ _ _ Cs Outside More);congruence.
- eexists; eexists;split;[exact Region|split;eassumption].
Qed.

Local Transparent balance_guard.
Local Opaque balance_length.
Lemma normal_balance_guard {F}(s z:state 64 F):code s=guest_table ->
evaluate(balance_guard,s)=(None,z) -> z=s /\ exists len,eval s balance_length=Some(ValWord len) /\w2n len<=32.
Proof.
intros C E;unfold balance_guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(eval s balance_length)as[[[len]| | ]|]eqn:Len;try discriminate E.
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 32:word 64))with 32 in E.
destruct(N.ltb_spec 32(w2n len))as[Big|Fit].
- exfalso;exact(mpt_fail_cannot_finish _ _ _ _ C E Logic.I).
- rewrite evaluate_eqn in E;injection E as <-;split;[reflexivity|exists len;auto].
Qed.
End Qa2H.

Module Qcvi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmT Qqf QgN Qax QnN QqV Qan QbR Qe6 QeU Qad Qaf QbK Qcv.
Import QT Qbm QU QhN QgY.
Open Scope N_scope.
Local Opaque evaluate.
Import QrU Qvj QzK Qzq Qid Qbc Qau QaU Qnk Qdk Qbo Qao QaI QaM QaG.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qvj Q9g.
Import Qsw QacN Qamq QzK Qid Qbq QeW.
Import asm.
Import panLang.
Import QZ.
Import Qa2H Qab.
Definition balance_reset:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition balance_scan:=match after_balance_guard with Seq _ (Seq _ (Seq scan _))=>scan|_=>Skip end.
Definition balance_done:=match after_balance_guard with Seq _ (Seq _ (Seq _ tail))=>tail|_=>Skip end.
Example scan_prefix_shape:after_balance_guard=Seq clear_balance (Seq balance_reset (Seq balance_scan balance_done)) /\
excludes_site lane_store decode_child clear_balance=true /\excludes_site lane_store decode_child balance_reset=true /\
excludes_site lane_store decode_child balance_done=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque balance_scan balance_done decoder_body after_balance_guard clear_balance.
Lemma lane_right {F}(s u:state 64 F)a b q:code s=guest_table ->excludes_site lane_store decode_child a=true ->
reached(Seq a b)s q u ->lane_store q=true ->exists z,evaluate(a,s)=(None,z) /\reached b z q u.
Proof.
intros C Left At Mark;destruct(reach_first _ _ _ _ At)as[(Eq & _)|(p & z & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[pose proof(excluded_reach _ _ no_nested_lane _ _ _ _ C Left More);congruence|eauto].
Qed.
Lemma read_balance_length {F}(s t:state 64 F):FLOOKUP(locals t)(strlit "f1")=FLOOKUP(locals s)(strlit "f1") ->
eval t balance_length=eval s balance_length.
Proof. intros H;cbn[balance_length eval];rewrite H;reflexivity. Qed.
Theorem reached_balance_scan {F}(start s u:state 64 F) p xs b ls rt q:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")xs ->QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
reached b(set_locals ls(dec_clock s))q u ->lane_store q=true ->
exists x out len,code x=guest_table /\reached balance_scan x q u /\has_word x account_output_key out /\w2n out+56<=scratchStart /\
eval x balance_length=Some(ValWord len) /\ w2n len<=32.
Proof.
intros M Base At Here Enter Visit Mark;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(lane_passed_guard en u q C Visit Mark)as(st & z & Region & Guard & Tail).
pose proof(path_code _ en C _ _ Region)as Cs;destruct(normal_balance_guard st z Cs Guard)as(-> & len & Len & Fit).
destruct scan_prefix_shape as(Shape & Clear & Reset & End);rewrite Shape in Tail.
assert(ClearAt:reached decoder_body en clear_balance st).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[exact Region|];rewrite(proj1(proj2(proj2 guard_shape))),Shape;apply seq_right_run,Guard. }
destruct(initialized_output_site start s st p xs decoder_body ls rt clear_balance M Base At Here Enter ClearAt eq_refl)as(out & Out & Ext).
destruct(lane_right _ _ _ _ _ Cs Clear Tail Mark)as(mid & Z & After).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Z)Cs)as Cm.
destruct(lane_right _ _ _ _ _ Cm Reset After Mark)as(x & Init & Last).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Init)Cm)as Cx.
assert(Scan:reached balance_scan x q u).
{ destruct(reach_first _ _ _ _ Last)as[(Eq & _)|(a & y & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[exact More|].
match goal with E:evaluate(balance_scan,_)=_ |- _=>pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)Cx)as Cy end.
pose proof(excluded_reach _ _ no_nested_lane balance_done y _ _ Cy End More);congruence. }
assert(Keep:forall k,k=account_output_key \/k=strlit "f1" -> FLOOKUP(locals x)k=FLOOKUP(locals st)k).
{ intros k Name;assert(Bind:framed k balance_reset=true /\framed k clear_balance=true) by(destruct Name as[->| ->];vm_compute;split;reflexivity).
rewrite(framed_sound k balance_reset (proj1 Bind) mid x None Init Logic.I);exact(framed_sound k clear_balance (proj2 Bind) st mid None Z Logic.I). }
exists x,out,len;split;[exact Cx|];split;[exact Scan|split;[unfold has_word;rewrite Keep by(left;reflexivity);exact Out|]].
split;[exact Ext|split;[rewrite(read_balance_length st x (Keep _ (or_intror eq_refl)));exact Len|exact Fit]].
Qed.
End Qcvi.

Module QcMF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmT Qqf QgN Qax QnN QqV Qan QbR Qe6 QeU Qad Qaf QbK Qcv.
Import QT Qbm QU QhN QgY.
Open Scope N_scope.
Local Opaque evaluate.
Import QrU Qvj QzK Qzq Qid Qbc Qau QaU Qnk Qdk Qbo Qao QaI QaM QaG.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qvj Q9g.
Import Qsw QacN Qamq QzK Qid Qbq QeW.
Import asm.
Import panLang.

Import Qab.
Import Qcvi Qa2H Qsw QrX Qnj QU Qaap QZ.
Definition scan_test:=Cmp Lower(Var Local(strlit "i"))balance_length.
Definition scan_body:=match balance_scan with While _ body=>body|_=>Skip end.
Definition position_expr:=Op Sub [Op Sub [balance_length;Const(n2w 1)];Var Local(strlit "i")].
Definition lane_expr:exp 64:=Op Add [Var Local account_output_key;Const(n2w 8);
Panop Mul [panLang.Shift ast.Lsr(Var Local(strlit "pos"))(Const(n2w 3));Const(n2w 8)]].
Definition put_lane:=match scan_body with Dec _ _ _ (Dec _ _ _ (Seq a _))=>a|_=>Skip end.
Definition next_byte:=match scan_body with Dec _ _ _ (Dec _ _ _ (Seq _ b))=>b|_=>Skip end.
Example decoder_scan_shape:balance_scan=While scan_test scan_body /\
scan_body=Dec(strlit "pos")One position_expr(Dec(strlit "lp")One lane_expr(Seq put_lane next_byte)) /\
framed (strlit "f1") scan_body=true /\framed account_output_key scan_body=true /\
excludes_site lane_store decode_child next_byte=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque balance_length evaluate.
Lemma scan_live {F}(x:state 64 F) len flag:eval x balance_length=Some(ValWord len) ->
eval x scan_test=Some(ValWord flag) ->flag<>n2w 0 ->
exists i,has_word x(strlit "i")i /\w2n i<w2n len.
Proof.
intros L E NZ;cbn[scan_test eval]in E;rewrite L in E.
destruct(FLOOKUP(locals x)(strlit "i"))as[[[i]| | ]|]eqn:I;try discriminate E.
exists i;split;[exact I|].
change(Some(ValWord(if word_lo i len then n2w 1 else n2w 0))=Some(ValWord flag))in E.
rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n len));[assumption|injection E as <-;contradiction].
Qed.
Lemma scan_iteration_origin {F}(x u:state 64 F) q out len:
code x=guest_table ->has_word x account_output_key out ->eval x balance_length=Some(ValWord len) ->
reached balance_scan x q u ->lane_store q=true ->exists entry i,code entry=guest_table /\reached scan_body entry q u /\
has_word entry account_output_key out /\eval entry balance_length=Some(ValWord len) /\
has_word entry(strlit "i")i /\w2n i<w2n len.
Proof.
remember(clock x)as k;revert x Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros x -> C Out Len At Mark;rewrite(proj1 decoder_scan_shape)in At.
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(a & y & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst.
- match goal with G:eval _ scan_test=_,NZ:_<>n2w 0 |- _=>
destruct(scan_live _ _ _ Len G NZ)as(i & I & Small) end.
exists (dec_clock x),i;split;[exact C|];split;[exact More|split;[exact Out|split;[exact Len|split;[exact I|exact Small]]]].
- lazymatch goal with E:evaluate(scan_body,dec_clock ?st)=(?r,?z),Good:?r=None \/?r=Some panSem.Continue |- _=>
assert(Sm:clock z<clock st) by(pose proof(evaluate_clock _ _ _ _ E);cbn[dec_clock set_clock clock]in *;lia);
assert(Flow:resumes r) by(destruct Good as[->| ->];exact Logic.I);
destruct decoder_scan_shape as(Shape & _ & F1 & Fo & _);
rewrite <-Shape in More;
refine(IH (clock z) Sm z eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ E) C) _ _ More Mark);
[unfold has_word;rewrite(framed_sound _ _ Fo _ _ _ E Flow);exact Out|
rewrite(read_balance_length (dec_clock st) z (framed_sound _ _ F1 _ _ _ E Flow));exact Len] end.
Qed.
Lemma position_value {F}(s:state 64 F) len i:
eval s balance_length=Some(ValWord len) ->has_word s(strlit "i")i ->
eval s position_expr=Some(ValWord((len-n2w 1)-i)%w).
Proof. intros L I;cbn[position_expr eval extra.OPT_MMAP];rewrite L,I;reflexivity. Qed.
Lemma position_fits len i: w2n i<w2n len -> w2n len<=32 ->w2n(((len-n2w 1)-i):word 64)%w<32.
Proof.
intros LT B;assert(P:w2n(len-n2w 1)%w=w2n len-1) by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n len);lia);reflexivity).
rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
Lemma lane_value {F}(s:state 64 F) out pos:
has_word s account_output_key out ->has_word s(strlit "pos")pos ->
eval s lane_expr=Some(ValWord(out+n2w(8+(w2n pos/8)*8))%w).
Proof.
intros D P;cbn[lane_expr eval extra.OPT_MMAP];rewrite D,P.
change(Some(ValWord(out+(n2w 8+(word_lsr pos 3*n2w 8+n2w 0)))%w)=Some(ValWord(out+n2w(8+(w2n pos/8)*8))%w)).
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n(word_lsr pos 3))at 1;rewrite word_mul_n2w,word_add_n2w,w2n_lsr;reflexivity.
Qed.
End QcMF.

Module Qapf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmT Qqf QgN Qax QnN QqV Qan QbR Qe6 QeU Qad Qaf QbK Qcv.
Import QT Qbm QU QhN QgY.
Open Scope N_scope.
Local Opaque evaluate.
Import QrU Qvj QzK Qzq Qid Qbc Qau QaU Qnk Qdk Qbo Qao QaI QaM QaG.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qvj Q9g.
Import Qsw QacN Qamq QzK Qid Qbq QeW.
Import asm.
Import panLang.

Import Qab.
Import QcMF Qcvi Qa2H Qamq QZ.
Lemma lane_decl_value {F} k sh e p(s t:state 64 F) q:
reached(Dec k sh e p)s q t ->lane_store q=true ->
exists v,eval s e=Some v /\reached p(set_var k v s)q t.
Proof.
intros At Mark;destruct(reach_first _ _ _ _ At)as[(Eq & _)|(a & z & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst;eauto.
Qed.
Lemma lane_body_pointer {F}(s t:state 64 F) e out len i dst:
code s=guest_table ->has_word s account_output_key out ->w2n out+56<=scratchStart ->
eval s balance_length=Some(ValWord len) ->has_word s(strlit "i")i ->w2n i<w2n len ->w2n len<=32 ->
reached scan_body s(Store(Var Local(strlit "lp"))e)t ->eval t(Var Local(strlit "lp"))=Some(ValWord dst) ->
w2n dst<scratchStart.
Proof.
intros C Out Ext Len I Active Bound At Read;destruct decoder_scan_shape as(_ & Body & _ & _ & End).
rewrite Body in At.
destruct(lane_decl_value _ _ _ _ _ _ _ At eq_refl)as(pos & Pos & Mid).
rewrite(position_value s len i Len I)in Pos;injection Pos as <-.
set(pos:=((len-n2w 1)-i)%w);set(mid:=set_var(strlit "pos")(ValWord pos)s)in *.
assert(O:has_word mid account_output_key out) by(unfold mid,account_output_key,has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(P:has_word mid(strlit "pos")pos) by(unfold mid,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(lane_decl_value _ _ _ _ _ _ _ Mid eq_refl)as(lp & Lp & Seq).
change(eval mid lane_expr=Some lp)in Lp;rewrite(lane_value mid out pos O P)in Lp;injection Lp as <-.
set(ptr:=(out+n2w(8+(w2n pos/8)*8))%w);set(entry:=set_var(strlit "lp")(ValWord ptr)mid)in *.
assert(Ptr:has_word entry(strlit "lp")ptr) by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Put:exists rhs,put_lane=Store(Var Local(strlit "lp"))rhs) by(eexists;reflexivity).
assert(Same:t=entry).
{ destruct(reach_first _ _ _ _ Seq)as[(Bad & _)|(a & z & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ More)as[(_ & Eq)|(a & z & Bad & _)];[symmetry;exact Eq|].
destruct Put as(rhs & Eq);rewrite Eq in Bad;inversion Bad.
- match goal with E:evaluate(put_lane,_)=_ |- _=>
assert(Cz:code z=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ E) C) end.
pose proof(excluded_reach _ _ no_nested_lane next_byte z _ _ Cz End More);discriminate. }
subst t;change(FLOOKUP(locals entry)(strlit "lp")=Some(ValWord dst))in Read;rewrite Ptr in Read;injection Read as <-.
assert(Small:w2n pos<32) by exact(position_fits len i Active Bound).
unfold ptr;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Ext;lia);lia.
Qed.
Theorem initialized_lane_room {F}(start s:state 64 F)p args b ls rt:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
decoder_lane_room(set_locals ls(dec_clock s)).
Proof.
intros M Base At Here Enter e u dst Visit Read.
pose proof(path_code _ _ (proj1 M) _ _ At)as C;pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
destruct(reached_balance_scan _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit eq_refl)
as(x & out & len & Cx & Scan & Out & Ext & Len & Bound).
destruct(scan_iteration_origin x u _ out len Cx Out Len Scan eq_refl)as(entry & i & Ce & In & O & L & I & Active).
exact(lane_body_pointer entry u e out len i dst Ce O Ext L I Active Bound In Read).
Qed.
End Qapf.

Module QavI.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import QpW QoN.
Local Opaque evaluate.
Import Qcl Qow QaR Qcn Qau QeV Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbK Qbt Qan Qa4.
Import QeB Qr4 Qow QbS Qcl Qyv QmZ.
Import Qox Qbm QgN QEU Qc6 Qab.
Import QFQ.
Import QPx QcD Q1Z Qjv Q3R QeR Qt5 Qbl Qce Q8Z QbC Qaq QaC QaI Qk9 Qd2 Qca.
Import QhI QHg Q2z Qid Qax Qbc QaM Qbq.
Import QZ QnJ Q5b.
Import asm.
Import panLang.
Import Qfa QP9 QLm.
Import Parameters.
Import QlB.
Import Quc Qns Qpl Qaa.
Import QCe QCf.
Import QI4 Qbv QqD Qs4 QbS QhR Qak Qav.
Import SourceSemantics Parameters.
Import Q7F.
Import Qpq.
Import QC9 QmU.
Import QvJ QGu QGI Qoj.
Import QHA Qabs QaG.
Import Qag9 Qcs Qfd QqC Qamq Qa5 Qbs QacN QpL Qapf QhK QaoQ.
Definition semantic_with_setter f:=semantic_query f ||bool_decide(f=strlit "htab_set").
Definition spatial_without_setter f:=account_writer f &&negb(semantic_with_setter f).
Example setter_account_frames:forallb(call_frame_check semantic_with_setter spatial_without_setter 12 10)account_queries=true.
Proof. vm_compute;reflexivity. Qed.
Theorem query_frame_with_setter input ctxt s0 k en addr initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 -> let start:=set_clock k s0 in
reached QG.entry_call start dispatch_body en ->scratchStart<=w2n addr ->
(forall p args,calls_here p(strlit "htab_set")args ->preserves_invocation dispatch_body en (tracked_word addr initial)p(strlit "htab_set")args) ->
(forall p args,calls_here p(strlit "decode_account_from_leaf")args ->
preserves_invocation dispatch_body en (tracked_word addr initial)p(strlit "decode_account_from_leaf")args) ->
forall p f args,List.In f account_queries ->calls_here p f args ->
preserves_invocation dispatch_body en (tracked_word addr initial) p f args.
Proof.
intros D start Root Floor Data Decode p f args Query Here.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Base:base_addr start=n2w sourceBase) by exact(declaration_base _ _ _ D).
refine(checked_call_frame semantic_with_setter spatial_without_setter 12 dispatch_body en addr C initial _ _ 10 p f args
((proj1(forallb_forall _ _))setter_account_frames f Query) Here).
- intros q g xs Hash Call u b ls rt r t Visit Val Enter E Flow;unfold semantic_with_setter in Hash;apply orb_true_iff in Hash as[Hash|Setter].
2:{ apply bool_decide_spec in Setter;subst g;exact(Data q xs Call u b ls rt r t Visit Val Enter E Flow). }
unfold semantic_query in Hash;apply orb_true_iff in Hash as[Hash|Dec].
2:{ apply bool_decide_spec in Dec;subst g;exact(Decode q xs Call u b ls rt r t Visit Val Enter E Flow). }
apply bool_decide_spec in Hash;subst g.
exact(dispatch_hash_invocation_frame start en u t q xs b ls rt r M Base Root Visit Call Enter E Flow
(word_points_to addr initial) ltac:(intros a Eq;change(a=addr)in Eq;subst;exact Floor) Val).
- intros q u g xs b ls rt Visit Call Class Enter;pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
unfold spatial_without_setter in Class;apply andb_true_iff in Class as[Class NoHash].
destruct(account_data_split _ Class)as[Eq|[Eq|Other]].
+ subst g;assert(G:global_word start(strlit "empty_trie_root")).
{ change(global_word s0(strlit "empty_trie_root"));eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(account_constructor_writes start u q xs b ls rt addr M Base G All Call Enter Floor).
+ subst g;destruct(reached_storage_key_range start M Base (initialized_sk_range _ _ D) q u All)as(buf & Buf & End).
destruct Enter as(vs & A & L & Tick);pose proof(path_code _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(storage_key_reached_writes (set_locals ls(dec_clock u))buf addr Cu Buf ltac:(lia)).
+ unfold account_remaining in Other;apply existsb_exists in Other as(z & In & Eq);apply bool_decide_spec in Eq;subst z.
destruct In as[<-|[<-|[<-|[<-|[]]]]].
* discriminate NoHash.
* discriminate NoHash.
* discriminate NoHash.
* exact(initialized_nibble_writes input ctxt s0 k _ _ _ _ _ _ _ addr D Root Visit Call Enter Floor).
Qed.
End QavI.

Module Qbm1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qan Qax QbY QaV Qfv QmE QG QU Qbp Qac QbE.
Open Scope N_scope.

Local Abbreviation root := QG.entry_call.
Local Abbreviation truncate := (function_body guestFn_htab_truncate).
Local Abbreviation rollback := (function_body guestFn_rollback_child_access).
Definition storage_tail := Seq (trunc_call 176 272) (panLang.Return (panLang.Const (n2w 0))).
Definition named_truncate (f:funname) := bool_decide (f=strlit "htab_truncate").
Definition truncate_site (p:prog 64) := match p with
| Call _ f _ | DecCall _ _ f _ _ => named_truncate f
| _ => false end.
Definition truncate_header (p:prog 64) := match p with
| Dec a One _ (Seq (While (Cmp Lower (Var Local b) _) _) (panLang.Return _)) =>
bool_decide (a=strlit "stride" /\ b=strlit "n")
| _ => false end.
Definition rollback_part (p:prog 64) := match p with
| Seq (Call _ f _) (panLang.Return _) => named_truncate f
| _ => truncate_site p end.

Example truncate_call_catalogue :
guest_sites truncate_site root = [trunc_call 168 264; trunc_call 176 272].
Proof. vm_compute;reflexivity. Qed.
Example truncate_entry_checks :
forallb (declaration_origin truncate_header named_truncate) (functions guestAst)=true /\
forallb (excluded_entry (disallowed_parent truncate_header (fun _=>false)) (fun _=>true))
(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example rollback_parent_catalogue :
guest_sites (immediate_mark rollback_part) root = [rollback;storage_tail].
Proof. vm_compute;reflexivity. Qed.
Example rollback_part_checks :
forallb (declaration_origin rollback_part (fun _=>false)) (functions guestAst)=true /\
forallb (excluded_entry (disallowed_parent rollback_part (immediate_mark rollback_part)) (fun _=>true))
(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque guest_table evaluate.
Lemma rollback_part_parent {F} (start s:state 64 F) p :
code start=guest_table -> reached root start p s -> rollback_part p=true ->
exists q u, reached root start q u /\ child_run q u p s /\ (q=rollback \/ q=storage_tail).
Proof.
intros Code At Part. destruct rollback_part_checks as [Decl Parents].
destruct (reached_incoming rollback_part (immediate_mark rollback_part) (fun _=>false)
Decl Parents root start s p Code eq_refl eq_refl At Part)
as (q & u & R & Edge & [Mark|(f & args & ls & rt & Bad & _)]).
2: discriminate Bad.
pose proof (reached_selected _ _ _ _ _ Code R Mark) as Found.
rewrite rollback_parent_catalogue in Found. exists q,u;split;[exact R|split;[exact Edge|]]. destruct Found as [<-|[<-|[]]];auto.
Qed.

Lemma reached_storage_tail {F} (start s:state 64 F) :
code start=guest_table -> reached root start storage_tail s ->
exists u, reached root start rollback u /\ evaluate (trunc_call 168 264,u)=(None,s).
Proof.
intros Code At. destruct (rollback_part_parent start s storage_tail Code At eq_refl)
as (q & u & Parent & Edge & [->| ->]); inversion Edge;subst; eauto.
Qed.

Definition rollback_prefix {F} (start caller:state 64 F) (table_slot saved_slot:N) :=
(table_slot=168 /\ saved_slot=264 /\ reached root start rollback caller) \/
(table_slot=176 /\ saved_slot=272 /\
exists before, reached root start rollback before /\ evaluate (trunc_call 168 264,before)=(None,caller)).

Lemma reached_truncate_call {F} (start caller:state 64 F) site :
code start=guest_table -> reached root start site caller -> truncate_site site=true ->
exists ti ni, site=trunc_call ti ni /\ rollback_prefix start caller ti ni.
Proof.
intros Code R Mark. pose proof (reached_selected _ _ _ _ _ Code R Mark) as Found.
rewrite truncate_call_catalogue in Found.
destruct Found as [<-|[<-|[]]].
- exists 168,264;split;[reflexivity|left;repeat split].
destruct (rollback_part_parent start caller _ Code R eq_refl)
as (q & u & At & Edge & [->| ->]); inversion Edge;subst;assumption.
- exists 176,272;split;[reflexivity|right;repeat split].
destruct (rollback_part_parent start caller _ Code R eq_refl)
as (q & u & At & Edge & [->| ->]); inversion Edge;subst.
eapply reached_storage_tail;eassumption.
Qed.

Example truncate_decl : FLOOKUP guest_table (strlit "htab_truncate") =
Some ([(strlit "t",One);(strlit "n",One)],(truncate,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma child_load_binding {F} (s:state 64 F) off v :
eval s (child_gas_load off)=Some v -> exists child,has_word s (strlit "child") child.
Proof.
unfold child_gas_load;cbn [eval extra.OPT_MMAP].
destruct (FLOOKUP (locals s) (strlit "child")) as [[[child]| | ]|] eqn:C;try discriminate.
intro;exists child;exact C.
Qed.

Lemma child_load_contents {F} (s:state 64 F) child off value :
has_word s (strlit "child") child -> eval s (child_gas_load off)=Some value ->
memaddrs s (child+n2w off)%w /\ value=ValWord (load_table (memory s) child off).
Proof.
intros C E. change (eval s (panLang.Load One (increment (strlit "child") (n2w off)))=Some value) in E.
cbn [eval] in E;rewrite (increment_eval s _ _ _ C) in E.
cbn [mem_load mem_load_f ValWord is_wf_shape] in E.
destruct (classical_dec _) as [Dom|];[|discriminate E].
rewrite (loaded_word (memory s) (child+n2w off)%w) in E. injection E as <-;auto.
Qed.

Theorem reached_truncate_operands {F} (start entry:state 64 F) :
code start=guest_table -> reached root start truncate entry ->
exists caller child ti ni,
rollback_prefix start caller ti ni /\ reached root start (trunc_call ti ni) caller /\
has_word caller (strlit "child") child /\
memaddrs caller (child+n2w ti)%w /\ memaddrs caller (child+n2w ni)%w /\
memory entry=memory caller /\
has_word entry (strlit "t") (load_table (memory caller) child ti) /\
has_word entry (strlit "n") (load_table (memory caller) child ni).
Proof.
intros Code R. destruct truncate_entry_checks as [Decl Parents].
destruct (reached_incoming truncate_header (fun _=>false) named_truncate Decl Parents
root start entry truncate Code eq_refl eq_refl R eq_refl)
as (site & caller & At & Edge & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]).
{ discriminate Bad. }
unfold named_truncate in Name;apply bool_decide_spec in Name;subst f.
assert (Mark:truncate_site site=true).
{ destruct site;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct (reached_truncate_call start caller site Code At Mark) as(ti & ni & -> & Prefix).
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals & Args & Lookup & _).
cbn [extra.OPT_MMAP] in Args.
destruct (eval caller (child_gas_load ti)) as [tab|] eqn:T;[|discriminate].
destruct (eval caller (child_gas_load ni)) as [saved|] eqn:N;[|discriminate].
injection Args as <-. destruct (child_load_binding caller ti tab T) as(child & C).
destruct (child_load_contents caller child ti tab C T) as(Dt & ->).
destruct (child_load_contents caller child ni saved C N) as(Dn & ->).
unfold lookup_code in Lookup;rewrite (path_code _ _ Code _ _ At),truncate_decl in Lookup.
destruct (_ && _)%bool in Lookup;[injection Lookup as <- <-|discriminate].
exists caller,child,ti,ni;repeat split;assumption.
Qed.
End Qbm1.

Module QaRr.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qbm1 QG QJ QQ Qa7N Qana QbE Qa82 QuP.
Open Scope N_scope.

Definition active_rollback_calls {F}(start:state 64 F):=forall caller child ti ni entry,
rollback_prefix start caller ti ni ->has_word caller(strlit "child")child ->
reached QG.entry_call start(function_body guestFn_htab_truncate)entry ->
memory entry=memory caller ->
let m:=memory caller in let tab:=load_table m child ti in let saved:=load_table m child ni in
has_word entry(strlit "t")tab ->has_word entry(strlit "n")saved ->
w2n saved<w2n(load_table m tab 24) ->load_table m tab 56<>n2w 0 ->
(exists fuel depth n,rollback_pass_bound fuel depth m tab saved=Some n /\ N.of_nat n<=2^64) \/
nonroot_repairs (function_body guestFn_htab_truncate) entry.

Theorem active_rollback_budget {F}(start:state 64 F):
code start=guest_table ->active_rollback_calls start ->
reached_budget QG.entry_call start(function_body guestFn_htab_truncate)(8+truncate_cost(2^64)).
Proof.
intros Code Active s r t k At Map Run Done Work.
destruct(reached_truncate_operands start s Code At) as(c & child & i & j & Prefix & Call & Ch & _ & _ & Mem & T & N).
set(tab:=load_table(memory c)child i) in *;set(saved:=load_table(memory c)child j) in *.
assert(Replay:forall fuel depth n,rollback_pass_bound fuel depth(memory c)tab saved=Some n ->
N.of_nat n<=2^64 ->k<=8+truncate_cost(2^64)).
{ intros fuel depth n Calc Cap;rewrite <-Mem in Calc.
pose proof(computed_rollback_function s t tab saved fuel depth r k n Map T N Calc Run Done Work)as B.
unfold rollback_function_quote,truncate_cost in *;lia. }
destruct(w2n(load_table(memory c)tab 24)<=?w2n saved) eqn:Paid.
- apply(Replay O O O);[cbn [rollback_pass_bound];rewrite Paid;reflexivity|cbn;lia].
- destruct(classical_dec(load_table(memory c)tab 56=n2w 0))as[Empty|Live].
+ apply(Replay 1%nat O 1%nat);[cbn [rollback_pass_bound];rewrite Paid,Empty;reflexivity|cbn;lia].
+ apply N.leb_gt in Paid.
destruct(Active c child i j s Prefix Ch At Mem T N Paid Live)as[(fuel & depth & n & Calc & Cap)|Repairs].
* exact(Replay fuel depth n Calc Cap).
* exact(rooted_function_budget _ _ Repairs s r t k (reached_root _ _) Map Run Done Work).
Qed.
End QaRr.

Module QdaX.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qi6.
Import QsI.
Import QaOO QbGn.
Import alignment.
Lemma relocation_memory_outside_heap {F} key off width q cap stride d (s t:state 64 F) tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,growth_locals s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
growth_stage_entry s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next (w fin:state 64 F), growth_stage_entry w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
gas_cell w tab off=panSem.Word heap /\ aligned 3 next /\ (forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->cell<>(tab+n2w off)%w ->memory w cell=memory s cell) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small (Code & T & Loc & N & Hp & Below & Limit) E.
destruct (heap_bind_exact_next key _ _ s t heap _ ret Code Hp Limit (growth_amount_named _ _ _ _ _ N (Width _ Loc)) E)
as (u & fin & next & Exact & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert (U:has_word u (strlit "t") tab /\ growth_locals u cap stride /\ has_word u (strlit "ncap") (n2w(2*cap)) /\ has_word u key heap).
{ destruct Loc as (Old & Str);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct (decide P) end;congruence. }
destruct U as (Tu & Locu & Nu & Dest).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert (Room:w2n heap+(cap+1)*d<=dimword 64) by (pose proof(w2n_lt next);nia).
destruct (copy_call_range u v (Var Local key) (table_arg off) _ heap ((cap+1)*d) Cu Dest (grow_amount_eval _ _ _ _ (proj1 Locu) (Width _ Locu)) Small Room Copy) as (Lv & Outside).
assert (Gv:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tu).
assert (Dv:has_word v key heap) by (unfold has_word;rewrite Lv;exact Dest).
destruct (return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct (stored_word _ _ _ (Var Local key) _ _ (increment_eval v _ _ (n2w off) Tv) Dv Put) as (_ & Slot & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert (Tw:has_word w (strlit "t") tab) by (unfold has_word;rewrite Lw;exact Tv).
assert (Locw:growth_locals w cap stride) by (unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu).
assert (Nw:has_word w (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lw,Lv;exact Nu).
assert (Hw:heap_ptr_at w next) by (unfold heap_ptr_at;rewrite Gw,Gv;exact Hu).
assert (Cw:code w=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold growth_stage_entry;repeat first [assumption|solve [lia]|split]|].
split;[exact Space|split;[exact Slot|split;[rewrite Exact;apply aligned_align|split;[|auto]]]].
intros cell Low Diff;rewrite Other by exact Diff;rewrite Outside by(destruct Low;[left;lia|right;nia]);rewrite Mu;reflexivity.
Qed.
End QdaX.

Module QdaY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import alignment.
Import QUx.
Import Qc6.
Import QU Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qi6.
Import QsI.
Import QaOO QhP QTR Quv.
Import QdA QaTn QaAC.
Import QhC QaUs.
Import QaRo.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QTR QaAC QUx Qc6 Qfo.
Import QaTn QaUs.
Import QaG.
Import Q3S QdaX.
Theorem grow_arrays_external {F}(s t:state 64 F) tab heap cap stride ret:
growth_stage_entry s tab heap cap stride ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->
(forall off, growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Entry Fit Large Run cell Low Apart;unfold grow_arrays in Run.
pose proof Entry as(_ & _ & _ & _ & _ & Before & Limit).
destruct(relocation_memory_outside_heap (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry Run) as(nodes & w & fin & Ew & KRoom & _ & _ & KeepK & R1 & F1).
destruct(relocation_memory_outside_heap (strlit "nodes") 40 (panLang.Const(n2w 32)) _ cap stride 32 w fin tab nodes ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew R1) as(order & x & z & Ex & NRoom & _ & _ & KeepN & R2 & F2).
destruct(relocation_memory_outside_heap (strlit "order") 48 (panLang.Const(n2w 8)) _ cap stride 8 x z tab order ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex R2) as(stop & y & last & Ey & ORoom & _ & _ & KeepO & R3 & F3).
destruct Ey as(_ & Ty & _ & Ny & _ & _ & _).
pose proof(grow_finish_outside y last tab cap ret Ty Ny R3) as End.
rewrite <-F1,<-F2,<-F3,End,KeepO,KeepN,KeepK;auto;try (apply Apart;unfold growth_header_offset;tauto);lia.
Qed.
Theorem grow_preserves_external {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->
(forall off, growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (oldcap & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (grow_arrays_external st last tab heap cap stride ret);[|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QdaY.

Module Q5S.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import alignment.
Import QUx.
Import Qc6.
Import QU Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qi6.
Import QsI.
Import QaOO QhP QTR Quv.
Import QdA QaTn QaAC.
Import QhC QaUs.
Import QaRo.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QTR QaAC QUx Qc6 Qfo.
Import Qai8 Qdt.
Import Qb9y.
Import Parameters SourceSemantics.
Import Qvc QaTm QVG Qb9n QbLd Qib Qjx Qcu5.
Import QaD Qcjg Qa6D QCq QkG QcF Qh9.
Import Qb9z Qe9 QwK QcV.

Import Qaa6 QjT Qjo QaC.
Import Qjp Qhj.
Import Q3S Q5c Qi6 Qpk Qa8.
Import QdaY.
Lemma grow_call_external {F}(s t:state 64 F) tab heap cap stride idx:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
leaf_table_slot s tab 80(n2w cap) ->leaf_table_slot s tab 8(n2w stride) ->leaf_table_slot s tab 64 idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
leaf_table_slot t tab 64 idx /\(forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->
(forall off,growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Low Lim (Dc & Cap) (Ds & Str) (Dn & Idx) Fit Large E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
split.
- split;[change(memaddrs mid (tab+n2w 64)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dn|].
pose proof(grow_header_result en mid tab heap cap stride 64 ret ltac:(auto) Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body) as Keep.
change(gas_cell mid tab 64=panSem.Word idx);change(gas_cell mid tab 64=gas_cell en tab 64) in Keep;exact(eq_trans Keep Idx).
- exact(grow_preserves_external en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body).
Qed.
Theorem node_allocation_external {F}(s t:state 64 F) tab heap cap stride next ret:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->
heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->cap<dimword 64 ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->
(forall off,(growth_header_offset off \/ off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run cell Below Apart.
assert(Dist:cell<>(tab+n2w 64)%w) by(apply Apart;right;reflexivity).
destruct (Head _ _ (or_introl eq_refl)) as (Df & F0).
destruct (Head _ _ (or_intror(or_introl eq_refl))) as (Dn & Nv).
rewrite new_node_shape in Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Df F0) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (G:eval one free_node_test=Some(ValWord(n2w 0))) by (unfold one;cbn [free_node_test eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply (skipped_guard _ _ _ _ _ _ G) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (n & finish & Read & Tail & ->).
change (eval one (table_arg 64)=Some n) in Read;rewrite (header_read_at _ _ _ _ T1 Dn Nv) in Read;injection Read as <-.
set (two:=set_var (strlit "next") (ValWord next) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qcu.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (Test:eval two grow_node_test=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert(I:has_word two(strlit "next")next) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next)) as [Grow|No].
- change(evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_external two u tab heap cap stride next Code T2 Hp Low Lim (conj Dc C) (conj Ds S) (conj Dn Nv) Fit Large Guard) as(Slot & Frame).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
exact(eq_trans(finish_node_footprint u finish tab next ret Tu Slot End cell Dist)(Frame cell Below (fun off H=>Apart off (or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u)) in Guard;rewrite evaluate_eqn in Guard;injection Guard as <-.
exact(finish_node_footprint two finish tab next ret T2 (conj Dn Nv) End cell Dist).
Qed.
End Q5S.

Module QdaZ.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF QCy.
Import Qa1 Qgz.
Import Q1i.
Import QsT Qa49.
Import Qbvu QVr Qi8 QagO QwK.
Import Qsy Q4G QF3 QbCE QWv.
Import Qcu6 Quq Qf3 QaG.
Import Q3S Q5S.
Theorem growing_internal_high {F}(s t:state 64 F) tab heap keys nodes order pos size stride cap idx bit ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
2<=cap ->cap<w2n idx<=cap+1 ->insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ (exists ns ord,array_ranges tab ns ord (2*cap) /\w2n heap<=w2n ns /\leaf_table_slot t tab 40 ns) /\
(forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as (Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.


assert (Fit:growth_fits cap stride /\ allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros d [->|[->| ->]];change (dimword 64) with 18446744073709551616;nia. }
destruct Fit as [Fit Large].
assert(Slots:growth_leaf_slots entry tab size pos) by (split;[exact Len|split;[exact Count|intros f [->|[->| ->]];first [exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(grown_node_table_layout entry z tab heap idx size stride pos cap id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia) ltac:(lia) Width ltac:(lia) Node) as (ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(unused_allocation_header entry z tab heap idx cap stride id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node) as (-> & Header).
unfold next_capacity in Header;destruct(N.ltb_spec cap (w2n idx));[|lia].
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
pose proof Lz as (Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(initialize_internal_effect pre fin tab ns idx bit ret Tp (bind_same _ _ _) Bp Ns Tail) as(Id & Domains & Writes).
split;[exact Id|split].
- exists ns,ord;split;[exact Range|]. split;[pose proof Lz as(_ & _ & Space & _);lia|split].
+ change(memaddrs fin (tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+ pose proof(internal_after_alloc_header pre fin tab ns ord (2*cap) idx bit ret Range ltac:(lia)
(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns)) (bind_same _ _ _) Bp Tail) as(_ & _ & Hdr).
exact(eq_trans(Hdr 40 ltac:(lia))(proj2 Ns)).
- intros cell High;transitivity(memory pre cell).
+ change(memory fin cell=memory pre cell);rewrite Writes,initialized_word_elsewhere;[reflexivity|].
apply(outside_array_excludes_node tab ns ord (2*cap) idx cell Range ltac:(lia));right;destruct Range as(_ & NR & OR);lia.
+ apply(node_allocation_external entry z tab heap cap stride idx _ (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node cell (or_intror High)).
intros off A E;apply(f_equal w2n)in E;unfold growth_header_offset in A;rewrite frame_slot_offset in E by(pose proof(w2n_lt heap);lia);lia.
Qed.
End QdaZ.

Module Qda0.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.
Import Qac2 Q4F Qjo Qjx QUn QCq.
Import Qa8Y QFn QwK QbPN.
Import QbCE Qi8.
Import Quq Qb9A Qf3 QaG Qcjh.
Import QhE Qbpo QcMl Qpk.
Import QdaZ QagO.
Theorem internal_resize_high {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros (Layout & Head) Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_internal_high entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call) as(-> & (ns & ord & Range & After & Ns) & Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns)) by(exact(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns))).
intros cell High;transitivity(memory pre cell).
- assert(NodeOut:outside_array cell ns ((2*cap+1)*32)) by(right;destruct Range as(_ & NR & OR);lia).
eapply(relink_outside_regions pre fin tab ns ord (2*cap) ni nl n p ret cell Range ltac:(intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt heap);lia);lia) NodeOut ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Tp Read (bind_same _ _ _));[apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact N]|apply bind_other;[discriminate|exact P]|exact Tail].

- exact(Frame cell High).
Qed.
Theorem edge_pair_high {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros (Lay & Head) Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & Globals & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros cell High;transitivity(memory pre cell).
- assert(Heap:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Globals;exact Hp).
exact(internal_resize_high pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) Heap Low Lim Min ltac:(lia) ltac:(lia) BN BP (mapped_preserved _ _ _ _ Call M)
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail cell High).
- apply(unused_leaf_outside_table entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head ltac:(lia) Pos Lay Call);right;change(w2n heap_limit)with 2952790016 in High;lia.
Qed.
End Qda0.

Module Qda1.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN Qac QNA QGG QSg QVP.
Import Qact Q4F QCq Q2m Qjo QUn.
Import QwK Qac3.
Import QcuR Qi8.
Import QcMm QhE QaG Qf3.
Import Qda0.
Theorem searched_pair_high {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M T D V Key Cut Leaf Parts Query Opp Path Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap) by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap) by(destruct Par as [(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros cell High;change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite <-Final,<-Fr.
assert(Hpu:heap_ptr_at u heap) by(change(heap_ptr_at(state_frame u)heap);rewrite Fr;exact Hp).
assert(Mu:mapped u) by(change(mapped(state_frame u));rewrite Fr;exact M).
destruct(N.lt_ge_cases(w2n next)cap)as[Free|Edge].
- apply(allocated_pair_outside u fin tab keys nodes order pos size stride cap next i p d value ret LayU ltac:(lia) Pos BN BP Mu Tu Du Vu I P Tail);right;change(w2n heap_limit)with 2952790016 in High;lia.
- exact(edge_pair_high u fin tab heap keys nodes order pos size stride cap next i p d value ret LayU Hpu Low Lim Min ltac:(lia) Pos BN BP Mu Tu Du Vu I P Tail cell High).
Qed.
End Qda1.

Module QRK.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN QNA QGG QSg QVP.
Import QCq Qjo Q8W QB4 QFn Qac Q8B.
Import Q6L QIS QkN QpI Qdt QVG.
Import QUn.
Import Qe9 QwK.
Import QcuS Qi8 QbCE.
Import QcMn QhE Quq QcMo QcU QaG Qf3.
Import Qda1.
Theorem comparison_high_cell {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Low Lim Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
intros cell High;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
apply(existing_value_keeps_cell pre fin nodes leaf value (Some(panSem.Return ret)) cell).
+ apply(header_read_at pre tab 40 nodes);[unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+ unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+ unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+ intro Eq;apply(outside_array_excludes_node tab nodes order cap leaf cell Range ltac:(pose proof(Before leaf Live);lia) ltac:(right;destruct Range as(_ & NR & OR);lia));exists 8;split;[cbn;tauto|exact Eq].
+ exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros cell High;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
exact(searched_pair_high pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) Side Opp Path New cell High).
Qed.
Theorem public_set_high_cell {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Min Hp Low Lim M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride) in *.
pose proof Routed as ((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n next) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
intros cell High;change(memory last cell=memory(state_frame s)cell);rewrite <-F0.
apply(comparison_high_cell st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(heap_ptr_at(state_frame st0)heap);rewrite F0;exact Hp.
- exact Low.
- exact Lim.
- exact Before.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact High.
Qed.
End QRK.

Module QbLm.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import QpW QoN.
Local Opaque evaluate.
Import Qcl Qow QaR Qcn Qau QeV Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbK Qbt Qan Qa4.
Import QeB Qr4 Qow QbS Qcl Qyv QmZ.
Import Qox Qbm QgN QEU Qc6 Qab.
Import QFQ.
Import QPx QcD Q1Z Qjv Q3R QeR Qt5 Qbl Qce Q8Z QbC Qaq QaC QaI Qk9 Qd2 Qca.
Import QhI QHg Q2z Qid Qax Qbc QaM Qbq.
Import QZ QnJ Q5b.
Import asm.
Import panLang.
Import Qfa QP9 QLm.
Import Parameters.
Import QlB.
Import Quc Qns Qpl Qaa.
Import QCe QCf.
Import QI4 Qbv QqD Qs4 QbS QhR Qak Qav.
Import SourceSemantics Parameters.
Import Q7F.
Import Qpq.
Import QC9 QmU.
Import QvJ QGu QGI Qoj.
Import QHA Qabs QaG.
Import Qag9 Qcs Qfd QqC Qamq Qa5 Qbs QacN QpL Qapf QhK QaoQ.
Import Qad Qae QRK Qb9 Qe8 Qm2 Qbw QcU Qe9.
Definition bounded_setter_table {F}(s:state 64 F)(tab:word 64):=exists hp limit size stride,
heap_ptr_at s hp /\w2n tab+88<=w2n limit /\w2n limit<=w2n hp /\w2n hp<=w2n heap_limit /\table_key_width size /\
(empty_owned_table s limit tab size stride no_segments \/live_heap_table s limit tab size stride).
Lemma bounded_setter_high {F}(s t:state 64 F)field holder tab key addr r:
mapped s ->field_table_entry s field holder tab key ->bounded_setter_table s tab ->w2n heap_limit<=w2n addr ->
evaluate(function_body guestFn_htab_set,s)=(r,t) ->finish_or_error r ->memory t addr=memory s addr.
Proof.
intros M Fields (hp & limit & size & stride & H & Fit & Floor & Hi & W & Shape) High E Done.
destruct(setter_completed_return s t r (proj1 M) E Done)as(rv & ->).
unfold field_table_entry in Fields;destruct(table_source field)as[[g off]name];destruct Fields as(_ & _ & _ & T & K & V).
destruct Shape as[(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _)|(ks & ns & ord & half & pos & next & R & Range & Count & Min & _)].
- apply(empty_setter_outside s t tab(n2w 1)size stride ks ns ord(n2w 0)(2*half)_ rv M T V Empty Head ltac:(change(1<=2*half);lia) ltac:(change(0<2*half);lia) Lay E);right;lia.
- exact(public_set_high_cell s t tab hp ks ns ord pos size stride (2*half) next _ key rv R (proj1 Range)(proj2 Range) ltac:(lia) ltac:(lia) H ltac:(lia) Hi M T V K W E addr High).
Qed.
End QbLm.

Module QQ0.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8 QbI.
Import QcT Qb9 QGV.
Import QQG.
Section UnionFootprint.
Context {F:Type}(initial start:state 64 F)(src dst:word 64)(size stride lanes:N)(segments:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis S:has_word start(strlit "src")src.
Hypothesis D:has_word start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.






End UnionFootprint.
End QQ0.

Module QWQ.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import Qg7 QQ0 QQG.
Definition segment_coverage (small large:word 64->N->Prop):=
forall b len a,small b len ->contained_word b len a ->exists c n,large c n /\contained_word c n a.
Lemma source_cover {F}(s:state 64 F) src size small large:
source_view src size small s ->segment_coverage small large ->source_view src size large s.
Proof.
intros View Cover t Dom Same.
destruct(View t Dom ltac:(intros b n a H A;destruct(Cover b n a H A) as(c & len & C & W);exact(Same c len a C W))) as(cnt & Count & Rows).
exists cnt;split;[exact Count|];intros i I.
destruct(Rows i I) as(ks & stride & ord & leaf & K & S & O & V & Fits & Words).
exists ks,stride,ord,leaf;repeat first[split;[assumption|]|exact Fits].
intros a W;destruct(Words a W) as(b & n & B & A);exact(Cover b n a B A).
Qed.
Theorem empty_source_view {F}(s:state 64 F) src size (segments:word 64->N->Prop):
w2n src+88<=dimword 64 ->leaf_table_slot s src 24 (n2w 0) ->
(exists b n,segments b n /\contained_word b n (src+n2w 24)%w) ->source_view src size segments s.
Proof.
intros Fit [D V] (b & n & B & A) t Dom Same;exists(n2w 0);split.
- split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite(Same b n _ B A);exact V].
- intros i I;change(w2n i<0) in I;lia.
Qed.
Theorem allocated_source_view {F}(s:state 64 F) src ks ns ord size stride lanes cap pos next segments:
ready_routed_table s src ks ns ord size stride cap pos next ->w2n next<=cap ->aligned 3 ks ->stride=8*lanes ->
segment_coverage(table_segment src ks ns ord cap stride)segments ->source_view src size segments s.
Proof.
intros R Nx Al St Cov;eapply source_cover;[|exact Cov].
apply(routed_source_view s src ks ns ord size stride lanes cap pos next _ R Nx Al St);unfold table_segment;auto.
Qed.
End QWQ.

Module QaSs.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import Qg7 QQ0 QQG.
Definition table_cell tab ks ns ord cap stride (a:word 64):=
exists b len,table_segment tab ks ns ord cap stride b len /\contained_word b len a.
Definition routed_table_assertion {F}(st:state 64 F) (tab ks ns ord:word 64) (size stride lanes cap:N) (pos next:word 64)
(Nx:w2n next<=cap)(Al:aligned 3 ks)(Step:stride=8*lanes)(Width:table_key_width size):heap_assertion.
Proof.
refine {|cells:=table_cell tab ks ns ord cap stride;
holds:=fun mem=>ready_routed_table (set_memory mem st) tab ks ns ord size stride cap pos next|}.
intros m m' Same R;apply(frame_routed_table (set_memory m st)(set_memory m' st) tab ks ns ord size stride lanes cap pos next R Nx Al Step Width eq_refl eq_refl).
intros b len a Reg Word;apply Same;exists b,len;auto.
Defined.
End QaSs.

Module Qnm.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Local Abbreviation new_body := (function_body guestFn_htab_new).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Definition record_table_load name off:exp 64:=panLang.Load One(global_field name(n2w off)).
Definition direct_union off:prog 64:=panLang.Call(Some(None,None))(strlit "htab_union_into")
[record_table_load(strlit "bs")off;record_table_load(strlit "ts")off].
Definition direct_union_order:list N:=[24;8;40;16;48].
Definition after_direct_unions:=match function_body guestFn_merge_tx_into_block with
Seq _ (Seq _ (Seq _ (Seq _ (Seq _ tail))))=>tail|_=>panLang.Skip end.
Example installed_union_order:function_body guestFn_merge_tx_into_block=
fold_right(fun off tail=>Seq(direct_union off)tail)after_direct_unions direct_union_order.
Proof. reflexivity. Qed.
Lemma record_table_loaded {F}(s:state 64 F) name base off tab:
FLOOKUP(globals s)name=Some(ValWord base) ->leaf_table_slot s base off tab ->
eval s(record_table_load name off)=Some(ValWord tab).
Proof.
intros G (D & H);change(eval s(gas_load name off)=Some(ValWord tab)).
apply(read_stored_scalar s (gas_addr name off) _ tab (gas_address_eval s _ base off G) D H).
Qed.
Lemma direct_union_return {F}(s t:state 64 F) off bs ts src dst:
code s=guest_table ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) ->
leaf_table_slot s bs off dst ->leaf_table_slot s ts off src ->evaluate(direct_union off,s)=(None,t) ->
exists en finish ret,child_run(direct_union off)s union_body en /\
has_word en(strlit "dst")dst /\has_word en(strlit "src")src /\state_frame en=state_frame s /\
evaluate(union_body,en)=(Some(panSem.Return ret),finish) /\state_frame t=state_frame finish.
Proof.
intros Code B T Dest Source Run;destruct(returning_local_call s t None _ _ Run) as(p & ls & sh & ret & fin & Enter & E & Frame & _).
pose proof Enter as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP] in Args;rewrite(record_table_loaded s _ bs off dst B Dest),(record_table_loaded s _ ts off src T Source) in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,union_decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?x)=_=>exists x,fin,ret end;split;[eapply called_run;exact Enter|].
repeat first[split;[reflexivity|]|split;[exact E|]|exact Frame].
Qed.
End Qnm.

Module Qdu.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qjb Qeb Qb9.


Import Qnm Qbx.
Definition mark_read_call off key:prog 64:=Call(Some(None,None))(strlit "htab_set")
[record_table_load(strlit "ts")off;Var Local(strlit key);panLang.Const(n2w 1)].
Definition after_account_mark body:=match body:prog 64 with Seq _ tail=>tail|_=>Skip end.
Example installed_account_marks:
function_body guestFn_get_account_optional=Seq(mark_read_call 8 "addr")(after_account_mark(function_body guestFn_get_account_optional)) /\
function_body guestFn_get_pre_state_account_optional=Seq(mark_read_call 8 "addr")(after_account_mark(function_body guestFn_get_pre_state_account_optional)).
Proof. split;reflexivity. Qed.
Lemma returning_mark_read {F}(s t:state 64 F) off name base src key:
code s=guest_table ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord base) ->
leaf_table_slot s base off src ->has_word s(strlit name)key ->evaluate(mark_read_call off name,s)=(None,t) ->
exists en fin ret,has_word en(strlit "t")src /\has_word en(strlit "key")key /\has_word en(strlit "value")(n2w 1) /\
state_frame en=state_frame s /\evaluate(setter,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros C G Cell Key Run;destruct(returning_local_call s t None _ _ Run) as(p & ls & sh & ret & fin & (vs & Args & Lookup & Tick) & E & Frame & _).
cbn [extra.OPT_MMAP] in Args;rewrite(record_table_loaded s _ base off src G Cell) in Args.
change(eval s(Var Local(strlit name))) with (FLOOKUP(locals s)(strlit name)) in Args.
unfold has_word in Key;rewrite Key in Args;cbn [eval] in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One))) by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>exists st,fin,ret end;repeat first[split;[reflexivity|]|split;[exact E|]|exact Frame].
Qed.
End Qdu.

Module Qj3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Definition block_mark_call:=Call(Some(None,None))(strlit "htab_set")(table_arguments block_reads).

Lemma returning_block_mark {F}(s t:state 64 F) owner tab ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->leaf_table_slot s owner 72 tab ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists en fin v key,state_frame en=state_frame s /\state_frame t=state_frame fin /\
has_word s(strlit "addr")key /\has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")(n2w 1) /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return v),fin).
Proof.
intros C Bs Slot Run.
change(evaluate(Seq block_mark_call (panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence block_mark_call _ _ _ _ eq_refl Run)as(u & Mark & Done).
rewrite evaluate_eqn in Done;injection Done as _ <-.
destruct(returning_local_call s u None _ _ Mark)as(p & ls & sh & v & fin & Enter & Body & Exit & _).
destruct(account_setter_entry s block_reads p ls sh C Enter)as(-> & h & actual & key & Fields & Addr).
set(en:=set_locals ls(dec_clock s))in *.
change(field_table_entry en block_reads h actual key)in Fields;pose proof Fields as(G & Dom & Cell & T & K & V).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord h))in G;rewrite Bs in G;injection G as <-.
change(gas_cell s owner 72=panSem.Word actual)in Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
exists en,fin,v,key;exact(conj eq_refl(conj Exit(conj Addr(conj T(conj K(conj V Body)))))).
Qed.
Theorem empty_block_read_frame {F}(s t:state 64 F) owner tab frontier size stride ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->leaf_table_slot s owner 72 tab ->
empty_owned_table s frontier tab size stride no_segments ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\live_heap_table t frontier tab size stride /\
forall a,w2n frontier<=w2n a ->memory t a=memory s a.
Proof.
intros M Bs Slot Empty Run.
destruct(returning_block_mark s t owner tab ret (proj1 M) Bs Slot Run)as(en & fin & v & key & Entry & Exit & _ & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
change(empty_owned_table(state_frame s)frontier tab size stride no_segments)in Empty;rewrite <-Entry in Empty.
destruct Empty as(ks & ns & ord & half & Lay & Head & Zero & Min & Ak & An & Ao & End & _).
set(cap:=2*half)in *.
destruct(empty_table_set_ready en fin tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word(n2w 1))v Me T V Zero Head
ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) Lay Body)as(Gl & Ready).
split;[change(globals(state_frame t)=globals s);rewrite Exit,<- (f_equal (@globals _ _) Entry:globals en=globals s);exact Gl|split].
- change(live_heap_table(state_frame t)frontier tab size stride);rewrite Exit.
exists ks,ns,ord,half,(n2w 1),(n2w 2);split;[exact(singleton_ready_routed fin tab ks ns ord size stride cap ltac:(unfold cap;lia) Ready)|].
change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1:word 64))with 1;unfold cap in *;repeat split;assumption||lia.
- intros a Bound;change(memory(state_frame t)a=memory s a);rewrite Exit,<- (f_equal (@memory _ _) Entry:memory en=memory s).
exact(empty_setter_outside en fin tab(n2w 1)size stride ks ns ord(n2w 0)cap _ v Me T V Zero Head
ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) Lay Body a (or_intror (N.le_trans _ _ _ End Bound))).
Qed.
End Qj3.

Module QlX.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qjb Qeb Qb9.


Import Qnm Qbx.
Import Qdu QaA.
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition system_after_new:=match function_body guestFn_process_unchecked_system_transaction with Seq _ q=>q|_=>Skip end.
Definition fresh_tx_call:prog 64:=Call(Some(None,None))(strlit "state_fresh_tx")[].
Lemma unary_return_entry {F}(s t:state 64 F) bind sh fn key tail callee psh val ret:
FLOOKUP(code s)fn=Some([(strlit "addr",One)],(callee,psh)) ->has_word s key val ->
evaluate(DecCall bind sh fn [Var Local key]tail,s)=(Some(panSem.Return ret),t) ->
exists en fin v,has_word en(strlit "addr")val /\state_frame en=state_frame s /\evaluate(callee,en)=(Some(panSem.Return v),fin).
Proof.
intros Decl K Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & p & ls & rt & v & z & u & Args & Lookup & Entry & _).
cbn [extra.OPT_MMAP eval] in Args;unfold has_word in K;rewrite K in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Entry with evaluate(_,?st)=_=>exists st,z,v end;split;[reflexivity|split;[reflexivity|exact Entry]].
Qed.
End QlX.

Module QcB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QaO QcC Qcv.
Import Qe6 QgY Qot Qbi.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC.
Import Parameters.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa Qad Qae QrF QGH QhO Qf2 QuY Qn8.
Import alignment.
Import Qab Q9S QaJ QaS Qdn Qb8 Qau.
Definition fresh_tx_call:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition fresh_tx_site(p:prog 64):=match p with panLang.Call _ f []=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example fresh_tx_writers_exclusion:forallb(excluded_entry fresh_tx_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fresh_tx_init_exclusion:forallb(excluded_entry fresh_tx_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fresh_tx_site_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
fresh_tx_site p=true ->reached QG.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach fresh_tx_site init_only fresh_tx_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel fresh_tx_site fresh_tx_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

Theorem reached_fresh_tx_records {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start fresh_tx_call s ->
evaluate(fresh_tx_call,s)=(None,t) ->
exists base stop,FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
heap_ptr_at t stop /\aligned 3 stop /\w2n base+72<=w2n stop<=w2n heap_limit /\
records_in_order t base (heap_next base(n2w 72)) stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(fresh_tx_site_heap start s fresh_tx_call M B eq_refl Site) as(base & Ptr & Low & Fit & Al).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some []=Some vs) in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(heap_transaction_record_tables st u base v Ms Ptr (conj Low Fit) Exec) as(Ts & stop & H & A & R & Rows) end.
exists base,stop;split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]].
exact(records_ignore_locals u (set_locals(locals s)u) _ _ _ _ eq_refl Rows).
Qed.
End QcB.

Module Qb9I.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx QhP.
Definition low_five (w:word 64):=w2n w mod 32.
Lemma low_five_nat n:low_five(n2w n)=n mod 32.
Proof.
unfold low_five;rewrite w2n_n2w;set(d:=dimword 64).
pose proof(N.div_mod n d ltac:(unfold d;discriminate)) as D.
replace n with (n mod d + ((n/d)*576460752303423488)*32) at 2 by(unfold d in *;change(dimword 64) with 18446744073709551616 in *;lia).
rewrite N.mod_add by lia;reflexivity.
Qed.
Lemma low_five_add (a b:word 64):low_five(a+b)%w=(low_five a+low_five b) mod 32.
Proof. unfold word_add;rewrite low_five_nat;unfold low_five;apply N.add_mod;lia. Qed.
Lemma low_five_stride (i:word 64):low_five(i*n2w 32)%w=0.
Proof. unfold word_mul;rewrite low_five_nat;change((w2n i*32)mod 32=0);apply N.mod_mul;lia. Qed.
End Qb9I.

Module QKs.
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
Import QT QU Qaj Qfv QdA Qba QfT Qkw QaC QaI QY.
Open Scope N_scope.
Import QfS Qae Qat QaB QN Qa8 Qdt.
Local Opaque evaluate guest_table.
Import Qad.
Import Qqc QgX QaU.
Import Qb9j QbGn.
Import Qtz Qb9I.
Import alignment.
Lemma aligned_heap_next_words p chunks:w2n p mod 8=0 ->w2n p+8*chunks+7<dimword 64 ->
w2n(heap_next p(n2w(8*chunks)))=w2n p+8*chunks.
Proof.
intros A Room;unfold heap_next;rewrite w2n_align;unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64)) with 7.
change(dimword 64) with 18446744073709551616 in *;change(2^3) with 8;rewrite !N.mod_small by lia.
pose proof(N.div_mod(w2n p)8 ltac:(lia));pose proof(N.div_mod(w2n p+(8*chunks+7))8 ltac:(lia));pose proof(N.mod_lt(w2n p+(8*chunks+7))8 ltac:(lia));lia.
Qed.
End QKs.

Module Qaa7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem first_mark_keeps_later_row {F}(s t:state 64 F) owner hp src frontier dst stop first later name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
88<=w2n owner -> w2n owner+72<=w2n src -> w2n frontier<=w2n dst ->
w2n stop<=w2n hp<=w2n heap_limit ->record_offset later+8<=72 ->
stored_record_table s owner src frontier first ->stored_record_table s owner dst stop later ->
has_word s(strlit name)key ->evaluate(mark_read_call(record_offset first)name,s)=(None,t) ->
globals t=globals s /\stored_record_table t owner dst stop later.
Proof.
intros M G H Floor Before Gap Bound SlotOff (Slot & Sh & First) (Field & Dh & Later) Key Mark.
destruct(returning_mark_read s t _ _ owner src key (proj1 M) G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(empty_owned_table(state_frame s)frontier src (record_key_size first)(record_stride first) no_segments)in First;rewrite <-Entry in First.
destruct First as(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(empty_table_set_ready en fin src (n2w 1) (record_key_size first)(record_stride first) ks ns ord
(n2w 0) cap (Word(n2w 1)) rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia) Lay Call)as(Gl & _).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,contained_word base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin src ks ns ord (n2w 0) (record_key_size first)(record_stride first) cap (n2w 1) hp key
(n2w 1) rv base bytes Me Hp ltac:(lia) (proj2 Bound) ltac:(unfold cap;lia) T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold table_outside_segment,segment_apart;destruct Where;repeat split;lia. }
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Mark)).
split;[change(globals(state_frame t)=globals(state_frame s));rewrite Exit,<-Entry;exact Gl|].
destruct Field as(D & WordAt);split.
- split;[rewrite Dom;exact D|]. unfold gas_cell;rewrite Frame with(base:=owner)(bytes:=72);try lia.
+ exact WordAt.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Dh|]. apply(empty_header_transport s t stop stop dst _ _ _ Later (N.le_refl _) Dom).
intros off Small;unfold gas_cell;apply(Frame dst 88);try lia.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qaa7.

Module Qbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Definition init_then_block (p:prog 64):=match p with Seq (Call _ f _) _=>bool_decide(f=strlit "state_init")|_=>false end.
Definition init_and_tail:=match prefix_target init_then_block [] (function_body guestFn_run_attempt)with Some q=>q|_=>Skip end.
Definition initialized_attempt_tail:=match init_and_tail with Seq _ q=>q|_=>Skip end.
Definition after_init_name f:=negb(existsb(fun n=>bool_decide(f=strlit n))["state_init";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"main"]).
Example initialized_tail_checked:
init_then_block init_and_tail=true /\ output_tail_floor_check initialized_attempt_tail=true /\
output_flow false initialized_attempt_tail=true /\checked_output_tails initialized_attempt_tail=true /\
keeps_key sk_key after_init_name initialized_attempt_tail=true /\
forallb(entry_ok sk_key after_init_name)(functions guestAst)=true /\
forallb(excluded_entry message_entry_observer Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qbb.

Module Qbr.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qbb QbB QaV.
Section Dominance.
Variables cut target:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint before_cut (p:prog 64):bool := cut p || (negb(target p) &&
match p with
|Seq a b|If _ a b=>before_cut a && before_cut b
|While _ b|Dec _ _ _ b=>before_cut b
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>allowed f && before_cut b
|Call _ f _=>allowed f|_=>true end).
Definition cut_entry (item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allowed(fst item)) ||before_cut(fst(snd(snd item))).
Hypothesis closed:forallb cut_entry(functions guestAst)=true.
Lemma cut_lookup fs f ps q sh:
forallb cut_entry fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(q,sh)) ->
allowed f=true ->before_cut q=true.
Proof.
intros T D A.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E).
unfold cut_entry in T;cbn [fst snd]in T;rewrite A in T;exact T.
Qed.
Local Opaque guestAst.
Local Transparent guest_table.
Lemma called_before_cut {F}(s:state 64 F) f args b ls rt:
code s=guest_table -> QJ.entry_call s f args b ls rt ->allowed f=true ->before_cut b=true.
Proof.
intros C (vs & _ & L & _) A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps [q sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
unfold guest_table in D;exact(cut_lookup (functions guestAst) f ps q sh closed D A).
Qed.
Lemma before_cut_step {F} p (s:state 64 F) q t:code s=guest_table -> child_run p s q t ->
cut p=false ->before_cut p=true -> before_cut q=true.
Proof.
intros C Step Off H;destruct Step;try exact H;cbn [before_cut]in H;rewrite Off in H;
apply andb_true_iff in H as[_ H];try exact H.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;destruct(negb _);tauto.
- eapply called_before_cut;[exact C|eassumption|].
destruct kind as [[dst [[tag [k h]]|]]|];try exact H;apply andb_true_iff in H;tauto.
- eapply called_before_cut;[exact C|eassumption|];apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
Qed.
Theorem reached_cut {F} root(start:state 64 F)p s:
code start=guest_table ->before_cut root=true ->before_cut p=false ->reached root start p s ->
exists q u,cut q=true /\reached root start q u /\reached q u p s.
Proof.
intros C Init Bad At.
assert(All:forall q u,reached root start q u ->before_cut q=true \/
exists b v,cut b=true /\reached root start b v /\ reached b v q u).
{ intros q u Visit;induction Visit as[|a x b v Prefix IH Edge];[left;exact Init|].
destruct IH as[Safe|(cmd & en & K & From & Path)].
- destruct(cut a)eqn:K;[right;exists a,x;split;[exact K|split;[exact Prefix|eapply reached_child;[apply reached_root|exact Edge]]]|].
left;exact(before_cut_step _ _ _ _ (path_code _ _ C _ _ Prefix) Edge K Safe).
- right;exists cmd,en;split;[exact K|split;[exact From|eapply reached_child;eassumption]]. }
destruct(All _ _ At)as[Q|Passed];[congruence|exact Passed].
Qed.
End Dominance.

Definition tail_marker (p:prog 64):bool:=match p with
|Seq Skip (Dec k _ _ (Dec n _ _ _))=>bool_decide(k=strlit "txs") && bool_decide(n=strlit "ntx")
|_=>false end.
Definition system_packet_site (p:prog 64):bool:=match p with
|Seq (Call _ f _) _=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Definition outside_names (bad:list mlstring) f:=negb(existsb(fun n=>bool_decide(f=n))bad).
Definition safe_before_init:=outside_names(map strlit
["execute_block";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example unique_initialized_tail:guest_sites tail_marker QG.entry_call=[initialized_attempt_tail].
Proof. vm_compute;reflexivity. Qed.
Example system_tail_dominance_checked:
forallb(cut_entry tail_marker system_packet_site safe_before_init)(functions guestAst)=true /\
before_cut tail_marker system_packet_site safe_before_init QG.entry_call=true /\
before_cut tail_marker system_packet_site safe_before_init system_incorporate_then_mark=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qbr.

Module Qe7.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbv QaxD Qcd QaL Qeo Qa3 QjE Qae Qad QaP Qag Qah QcC Qaf QgN Qab Qdk QaA QqV Qat.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_key_alloc:=match Qa3.journal_tail with Seq _ q=>q|_=>Skip end.
Definition starts_key_alloc (p:prog 64):=match p with Seq a _=>sk_alloc_mark a|_=>false end.
Example initializer_to_key:
prefix_target starts_key_alloc [] (function_body guestFn_state_init)=Some Qa3.journal_tail.
Proof. vm_compute;reflexivity. Qed.

Theorem returned_initializer_key_floor {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists buf,FLOOKUP(globals t)(strlit "sk_buf")=Some(ValWord buf) /\
allocated_through(w2n buf+64)(globals t).
Proof.
intros M Base Site Run.
destruct(checked_prefix_path _ _ _ _ initializer_to_key _ _ _ _ _ Site Run)
as(u & last & Path & At & _ & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(final & E & Eq).
rewrite Run in E;injection E as <-;pose proof(f_equal snd Eq)as G;change(globals t=globals last)in G;rewrite G.
assert(Here:reached QG.entry_call start sk_alloc u)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(source_selected_heap sk_alloc_mark (proj1 sk_alloc_heap_observer)(proj2 sk_alloc_heap_observer)
eq_refl eq_refl eq_refl start u sk_alloc M Base (buffer_alloc_selected _ _) Here)
as(hp & H & _ & Lim & _).
change(evaluate(Seq sk_alloc after_key_alloc,u)=(Some(panSem.Return ret),last))in Body.
destruct(returning_sequence sk_alloc after_key_alloc u last ret eq_refl Body)as(mid & A & Tail).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M At).
pose proof(mapped_preserved _ _ _ _ A Mu)as Mm.
pose proof(proj1 Mu)as C.
unfold sk_alloc,buffer_alloc in A;rewrite evaluate_eqn in A;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND] in A.
destruct(lookup_code(code u)(strlit "alloc")[ValWord(n2w 64)]) as[[p [ls rt]]|] eqn:L;[|discriminate A].
destruct(clock u=?0);[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock u))) as[[r|]fin] eqn:Allocate;[destruct r|];try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st fin (n2w 64) v C eq_refl Allocate)
as(buf & AtHeap & Room & Bound & -> & Mem & Globals)end.
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord buf))in AtHeap;rewrite H in AtHeap;injection AtHeap as <-.
exists hp;split.
- change(FLOOKUP(globals last)sk_key=Some(ValWord hp));rewrite(run_keeps_key _ _ sk_alloc_callees (after_key_alloc,set_global sk_key (ValWord hp)(set_locals(locals u)fin)) (proj1 Mm) (eq_refl:keeps_key sk_key Qcd.writer_family after_key_alloc=true) _ _ Tail).
change(FLOOKUP(globals fin |+ (sk_key,ValWord hp))sk_key=Some(ValWord hp));rewrite FLOOKUP_UPDATE;reflexivity.
- refine(table_run_floor _ _ after_key_alloc _ _ eq_refl Mm _ Tail (or_intror(ex_intro _ ret eq_refl))).
exists(heap_next hp(n2w 64));split.
+ change(FLOOKUP(globals fin |+ (sk_key,ValWord hp))(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 64))));rewrite FLOOKUP_UPDATE,Globals,FLOOKUP_UPDATE;reflexivity.
+ exact(conj(Room Lim)Bound).
Qed.
End Qe7.

Module Qcvj.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qat QaL QJ QaU.
Definition witness_split:=function_body guestFn_ssz_split_var_list.
Definition nonempty_witness:=match witness_split with Seq _ q=>q|_=>panLang.Skip end.
Definition count_binding:=match nonempty_witness with Seq _ (Dec _ _ _ (Seq _ b))=>b|_=>panLang.Skip end.
Definition count_body:=match count_binding with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition count_read:=match count_binding with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition count_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "count")|_=>false end.
Definition split_return(p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Definition result_pair:=panLang.RStruct[Var Local(strlit "arr");Var Local(strlit "count")]:exp 64.
Definition count_below bound (ret:panSem.v 64):=exists a c,ret=panSem.RStruct[a;ValWord c] /\w2n c<bound.
Definition offset_binding:=match nonempty_witness with Seq _ q=>q|_=>panLang.Skip end.
Definition offset_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "first")|_=>false end.
Definition offset_read:=match offset_binding with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition offset_tail:=match offset_binding with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition decoded_count_bound limit:=forall F(s:state 64 F) v,eval s offset_read=Some v ->
exists w,v=ValWord w /\w2n(word_lsr w 2)<limit.
Lemma nonempty_count_below {F}(s t:state 64 F) ret limit:decoded_count_bound limit ->
evaluate(nonempty_witness,s)=(Some(panSem.Return ret),t) -> count_below limit ret.
Proof.
intros Limit E;assert(P0:prefix_target offset_mark [] nonempty_witness=Some offset_binding) by reflexivity.
destruct(checked_prefix _ _ _ _ P0 _ _ _ _ _ (reached_root _ _) E) as(q & fin0 & _ & _ & Enter).
destruct(returned_decl (strlit "first") One offset_read offset_tail q fin0 ret Enter) as(raw & last0 & Raw & Tail & _).
destruct(Limit F q raw Raw) as(first & -> & Small).
assert(P:prefix_target count_mark [strlit "first"] offset_tail=Some count_binding) by reflexivity.
destruct(checked_prefix _ _ _ _ P _ _ _ _ _ (reached_root _ _) Tail) as(b & fin & _ & Kept & Dec).
assert(Fst:has_word b(strlit "first")first) by(unfold has_word;rewrite(Kept _ (or_introl eq_refl));apply bind_same).
destruct(returned_decl (strlit "count") One count_read count_body b fin ret Dec) as(value & z & Read & Body & _).
cbn [count_read count_binding nonempty_witness witness_split function_body guestFn_ssz_split_var_list body eval] in Read;rewrite Fst in Read;injection Read as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
assert(Q:prefix_target split_return [strlit "count"] count_body=Some(panLang.Return result_pair)) by reflexivity.
destruct(checked_prefix _ _ _ _ Q _ _ _ _ _ (reached_root _ _) Body) as(u & last & _ & Slots & Last).
assert(Count:FLOOKUP(locals u)(strlit "count")=Some(ValWord(word_lsr first 2))) by(rewrite(Slots _ (or_introl eq_refl));apply bind_same).
rewrite evaluate_eqn in Last;cbn [evaluate_body] in Last.
cbn [result_pair eval extra.OPT_MMAP option_map] in Last;destruct(FLOOKUP(locals u)(strlit "arr")) as[a|];[|discriminate Last].
rewrite Count in Last;cbn [option.OPTION_BIND] in Last;destruct(_<=?_) in Last;[injection Last as <- _|discriminate].
exists a,(word_lsr first 2);auto.
Qed.
Theorem witness_split_count_below {F}(s t:state 64 F) ret limit:0<limit ->decoded_count_bound limit ->
evaluate(witness_split,s)=(Some(panSem.Return ret),t) -> count_below limit ret.
Proof.
intros Pos Bound E;change(evaluate(Seq (If(Cmp Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip) nonempty_witness,s)=(Some(panSem.Return ret),t)) in E.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s(Cmp Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))) as[[[w]| | ]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip) in E;apply(nonempty_count_below _ _ _ _ Bound E)].
rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP option_map option.OPTION_BIND] in E;destruct(_<=?_) in E;[injection E as <- _|discriminate].
exists(ValWord(n2w 0)),(n2w 0);split;[reflexivity|exact Pos].
Qed.
Import QP8.
Lemma witness_offset_count_bound:decoded_count_bound (2^30).
Proof.
intros F s v E;destruct(installed_split_first F s v E) as(w & -> & Small).
exists w;split;[reflexivity|rewrite w2n_lsr;change(w2n w/4<1073741824);change(w2n w<4294967296) in Small;lia].
Qed.
End Qcvj.

Module QbcI.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qat QaL QJ QaU.
Definition return_site (p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Definition bytes_validation:=match function_body guestFn_decode_bytes_list with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma bytes_validation_returns_split {F}(s t:state 64 F) value ret:
FLOOKUP(locals s)(strlit "r")=Some value ->
evaluate(bytes_validation,s)=(Some(panSem.Return ret),t) ->ret=value.
Proof.
intros R E.
assert(P:prefix_target return_site [strlit "r"] bytes_validation=Some(panLang.Return(Var Local(strlit "r")))) by reflexivity.
destruct(checked_prefix _ _ _ _ P bytes_validation s s t ret (reached_root _ _) E) as(b & last & _ & Slots & Run).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite(Slots _ (or_introl eq_refl)),R in Run;destruct(_<=?_) in Run;congruence.
Qed.
Lemma resolved_split_body f ps body sh (vs:list(panSem.v 64)) p ls rt :
FLOOKUP guest_table f=Some(ps,(body,sh)) ->lookup_code guest_table f vs=Some(p,(ls,rt)) ->p=body.
Proof. intros D L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;congruence. Qed.
Lemma bytes_list_split_result {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists entry z:state 64 F,code entry=guest_table /\evaluate(function_body guestFn_ssz_split_var_list,entry)=(Some(panSem.Return ret),z).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & _).
assert(Fn:FLOOKUP guest_table(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(function_body guestFn_ssz_split_var_list,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(resolved_split_body _ _ _ _ _ _ _ _ Fn Look) as Eq;subst b.
lazymatch type of Tail with evaluate(_,?bound)=_=>assert(V:FLOOKUP(locals bound)(strlit "r")=Some val) by(cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(bytes_validation_returns_split bound last val ret V Tail) as -> end.
exists(set_locals ls(dec_clock s)),z;split;[exact C|exact Call].
Qed.
Import Qcvj.
Theorem decoded_witness_row_count {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists a n,ret=panSem.RStruct[a;ValWord(n2w n)] /\n<1073741824.
Proof.
intros C E;destruct(bytes_list_split_result s t ret C E) as(entry & z & _ & Split).
destruct(witness_split_count_below entry z ret (2^30) eq_refl witness_offset_count_bound Split) as(a & c & -> & Small).
exists a,(w2n c);rewrite n2w_w2n;auto.
Qed.
End QbcI.

Module Qbsc.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QaQA QaYJ QaXf Qtv Qacr Qfz Q0T.
Definition db_result:=panLang.Return(Var Local(strlit "t")):prog 64.
Definition db_iter:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq row_loop db_result).
Definition db_iter_price n:=2+(1+(counted_database_work n+2)).
Definition db_count_price n:=2+(1+(doubling_work+(statement_steps db_tail+(163065+db_iter_price n)))).
Lemma counted_database_iter {F}(s:state 64 F)total:mapped s ->has_word s(strlit "n")total ->
work_at s db_iter(db_iter_price(w2n total)).
Proof.
intros M N r t k E Nt W;unfold db_iter_price;apply(fine_decl_at (strlit "i") One (panLang.Const(n2w 0)) (Seq row_loop db_result) s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
intros fin0 out0 k0;refine(seq_work_after row_loop db_result en _ _ _ _ out0 fin0 k0).
- intros o u h;apply(counted_database_rows en u total o h M);apply bind_other;[discriminate|exact N].
- intros u Pass;intros o t0 h;apply(@normal_quote_sound F database_constructor database_constructor_sound db_result 2 eq_refl u o t0 h (mapped_preserved _ en _ _ Pass M)).
Qed.
Theorem counted_database_price {F}(s:state 64 F)total:mapped s ->has_word s(strlit "n")total ->
work_at s (function_body guestFn_nodedb_build)(db_count_price(w2n total)).
Proof.
intros M N r t k E Nt W;unfold db_count_price;apply(fine_decl_at (strlit "cap") One (panLang.Const(n2w 4)) (Seq db_capacity db_tail) s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as <-;set(en:=set_var(strlit "cap")(ValWord(n2w 4))s).
intros fin0 out0 k0;refine(seq_work_after db_capacity db_tail en _ _ _ _ out0 fin0 k0).
- intros o u h;exact(@database_doubling_work F en o u h M).
- intros mid Made;pose proof(mapped_preserved _ en _ _ Made M) as Mm.
assert(Fixed:has_word mid(strlit "n")total) by(unfold has_word;rewrite(QaM.framed_sound (strlit "n") db_capacity eq_refl en mid _ Made Logic.I);apply bind_other;[discriminate|exact N]).
apply(returned_binding_work_at _ _ _ _ db_iter _ _ mid (fun _ _=>True));[exact Mm| |].
+ intros ps b sh ls D;split;[|auto];intros o u h;exact(database_constructor_sound _ _ _ _ 163065 D eq_refl (set_locals ls(dec_clock mid)) o u h Mm).
+ intros u val Mu _;apply counted_database_iter;[exact Mu|apply bind_other;[discriminate|exact Fixed]].
Qed.
Lemma database_count_price_monotone a b:a<=b ->db_count_price a<=db_count_price b.
Proof.
intro Le;unfold db_count_price,db_iter_price,counted_database_work;repeat apply N.add_le_mono_l.
apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,Le.
Qed.
End Qbsc.

Module QaWd.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QaQA QaYJ QaXf Qtv Qacr Qfz Q0T.
Import QbcI Qbsc.
Import QY QJD Qci QJ Qai5.
Definition witness_database_args off:=[header_load(strlit "si")off;header_load(strlit "si")(off+8)].
Theorem stored_database_call_price {F}(s t:state 64 F)si off n p ls rt r k:
mapped s ->has_word s(strlit "si")si ->gas_cell s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->
QJ.entry_call s (strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->r<>Some panSem.TimeOut ->
source_work statement_steps p(set_locals ls(dec_clock s))=Some k ->k<=db_count_price n.
Proof.
intros M Si Cell Small (vs & Args & Look & Fuel) E Good W;cbn [witness_database_args extra.OPT_MMAP] in Args.
destruct(eval s(header_load(strlit "si")off)) as[a|] eqn:A;[|discriminate Args].
destruct(eval s(header_load(strlit "si")(off+8))) as[b|] eqn:B;[|discriminate Args];injection Args as <-.
destruct(scalar_load_word _ _ _ B) as(count & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w(off+8)) Si) B) as Match.
change(gas_cell s si(off+8)=panSem.Word count) in Match;rewrite Cell in Match;injection Match as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations)) in Look;
destruct(_ && _)%bool in Look;[injection Look as P L T;subst p ls rt|discriminate].
lazymatch type of E with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Count:has_word en(strlit "n")(n2w n)) by reflexivity.
pose proof(counted_database_price en (n2w n) M Count r t k E Good W) as Bound.
rewrite w2n_n2w,N.mod_small in Bound by(change(n<18446744073709551616);lia);exact Bound.
Qed.
Import Qcp.
Definition database_call_site key:=match find_binding key(function_body guestFn_run_attempt) with Some b=>b|None=>panLang.Skip end.
End QaWd.

Module Qcvk.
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
Import QN QT QU QQ QaNg Qa6J QaQA QaEd QcM Qbel QaM QaU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition database_fill:=Dec(strlit "i") One(panLang.Const(n2w 0))(Seq row_loop(panLang.Return(Var Local(strlit "t")))).
Lemma database_fill_shape:db_tail=DecCall(strlit "t")One(strlit "htab_new")[panLang.Const(n2w 32);Var Local(strlit "cap")] database_fill.
Proof. reflexivity. Qed.
Theorem returned_database_fill {F}(s t:state 64 F)tab keys nodes order cap total base st pad out a ret:
mapped s ->node_database_index s tab keys nodes order cap 0 ->
has_word s(strlit "n")total ->has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")base ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
2*w2n total+2<=cap ->cap<dimword 64 ->
evaluate(database_fill,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ memory t a=memory s a /\node_database_index t tab keys nodes order cap(w2n total).
Proof.
intros M Idx Nn T Base St Pad Out As Ap S P O Lo Room Cap Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & z & [= <-] & SeqRun & ->).
set(b:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
rewrite evaluate_eqn in SeqRun;cbn [evaluate_body] in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(row_loop,b)) as[[r|]u] eqn:Loop in SeqRun.
{ injection SeqRun as -> _;exact(False_rect _ (byte_flow_sound row_loop eq_refl _ _ _ Loop)). }
assert(Slot:forall k w,k<>strlit "i" ->has_word s k w ->has_word b k w).
{ unfold has_word,b;cbn [set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Tb:has_word b(strlit "t")tab) by(apply Slot;[discriminate|exact T]).
destruct(database_rows_frame b u tab keys nodes order cap total base st pad out a M Idx
ltac:(unfold has_word,b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)
(Slot (strlit "n") total ltac:(discriminate) Nn) Tb (Slot (strlit "slice_arr") base ltac:(discriminate) Base) St Pad Out As Ap S P O Lo Room Cap Loop) as(Mem & Final).
pose proof(framed_sound(strlit "t") row_loop eq_refl b u None Loop Logic.I) as Fixed.
rewrite evaluate_eqn in SeqRun;cbn [evaluate_body eval] in SeqRun;rewrite Fixed,Tb in SeqRun.
destruct(_<=?_) in SeqRun;[|discriminate];injection SeqRun as <- <-.
split;[reflexivity|];split;[exact Mem|].
apply(database_index_below_write u _ tab keys nodes order cap(w2n total) Final);reflexivity.
Qed.
End Qcvk.

Module Qda2.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qhv QaEd.
Lemma capacity_test_value {F}(s:state 64 F) n cap:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "cap")cap ->
2*n+2<dimword 64 ->
eval s db_test=Some(ValWord(if w2n cap <? 2*n+2 then n2w 1 else n2w 0)).
Proof.
intros N C Fit;cbn [db_test db_capacity function_body guestFn_nodedb_build body eval extra.OPT_MMAP];rewrite C,N.
change(Some(@ValWord 64 (if word_cmp Lower cap ((n2w 2*n2w n)+(n2w 2+n2w 0))%w then n2w 1 else n2w 0))=Some(ValWord(if w2n cap <? 2*n+2 then n2w 1 else n2w 0))).
cbn [word_cmp];try rewrite(proj1 WORD_ADD_0);try rewrite word_mul_n2w,word_add_n2w;rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit.
destruct(w2n cap <? 2*n+2);reflexivity.
Qed.
Theorem database_capacity_range {F}(s t:state 64 F)n cap ceiling:has_word s(strlit "n")(n2w n) ->
has_word s(strlit "cap")cap ->2*n+2<dimword 64 ->w2n cap<=ceiling ->2*(2*n+2)<=ceiling ->evaluate(db_capacity,s)=(None,t) ->
exists final,has_word t(strlit "cap")final /\2*n+2<=w2n final<=ceiling /\has_word t(strlit "n")(n2w n).
Proof.
intros Len Cap Fit Hi Max;remember(clock s) as fuel;revert s cap Heqfuel Len Cap Hi;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s cap -> Len Cap Hi Run;change(evaluate(While db_test(double_local(strlit "cap")),s)=(None,t)) in Run.
rewrite(evaluate_eqn(While _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(capacity_test_value s n cap Len Cap Fit) in Run.
destruct(N.ltb_spec (w2n cap)(2*n+2)) as[Small|Room].
- cbn [ValWord] in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite(doubling_step (dec_clock s)(strlit "cap")cap Cap) in Run.
eapply(IH (clock s-1) ltac:(lia) (set_var(strlit "cap")(ValWord(word_lsl cap 1))(dec_clock s)) (word_lsl cap 1) eq_refl);[apply bind_other;[discriminate|exact Len]|apply bind_same| |exact Run].
change(w2n(n2w(w2n cap*2):word 64)<=ceiling);rewrite w2n_n2w;apply N.le_trans with(w2n cap*2);[apply N.Div0.mod_le|lia].
- injection Run as <-;exists cap;auto.
Qed.
End Qda2.

Module Qcvl.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN QNA QGG QSg QVP.
Import QCq Qjo Q8W QB4 QFn Qac Q8B.
Import Q6L QIS QkN QpI Qdt QVG.
Import QUn.
Import Qe9 QwK.
Import QcU.
Import QeQ Qcg Qi8 Qeb Qm2 Qg5 QmH Qgi QZ.
Import Qad QaD Qae QY.
Import Qa1 QeJ QaNg QbVO Qa9 Qaee QaG QoO QdG QbT QuK.
Import Qa6J Qau Qai5.
Import Parameters.
Import Qft QJ2 Qda2 QaEd Qhv Q7l.
Lemma witness_capacity_falls_through {F}(s t:state 64 F)n:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "cap")(n2w 4) ->n<1073741824 ->
evaluate(db_capacity,s)=(None,t) ->
exists cap,has_word t(strlit "cap")(n2w cap) /\2*n+2<=cap<=4294967296 /\has_word t(strlit "n")(n2w n).
Proof.
intros N C Limit E;destruct(database_capacity_range s t n (n2w 4) 4294967296 N C
ltac:(change(2*n+2<18446744073709551616);lia) ltac:(change(4<=4294967296);lia) ltac:(lia) E) as(w & Out & Bounds & Len).
exists(w2n w);rewrite n2w_w2n;auto.
Qed.
Theorem new_witness_database {F}(s t:state 64 F)tab n cap ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "key_len")(n2w 32) ->has_word s(strlit "cap")(n2w cap) ->2*n+2<=cap<=4294967296 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\(exists keys nodes order,node_database_index t tab keys nodes order cap 0) /\
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M H (Low & High) Al Key Cap Bounds E.
destruct(constructor_insert_layout s t tab 32 32 cap ret M H Low High Al Key Cap ltac:(lia)
ltac:(change((cap+1)*32<18446744073709551616);lia) eq_refl ltac:(lia)
ltac:(change((cap+1)*32<18446744073709551616);lia) E) as(-> & keys & nodes & order & Lay & Header & Empty).
split;[reflexivity|];split;[exists keys,nodes,order;left;split;[reflexivity|exact(conj Empty(conj Lay Header))]|exact(constructor_heap_prefix s t tab _ M H High E)].
Qed.
End Qcvl.

Module Qda3.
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
Import QN QT QU QQ QaNg Qa6J QaQA QaEd QcM Qbel QaM QaU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qcvk Qcvl QaNZ Qat Qad Qae QZ Qai5 QaW Qhl QN QaZ Qba.
Theorem returned_database_tail {F}(s t:state 64 F)tab cap total base st pad out a ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "cap")(n2w cap) ->has_word s(strlit "n")total ->has_word s(strlit "slice_arr")base ->
2*w2n total+2<=cap<=4294967296 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
evaluate(db_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ memory t a=memory s a /\ exists keys nodes order,node_database_index t tab keys nodes order cap(w2n total).
Proof.
intros M Hp Range Al Cp Nn Base Bounds St Pad Out As Ap S P O Lo Run.
rewrite database_fill_shape in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(vs & pc & ls & rt & v & mid & z & Args & Look & Call & Fill & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Cp in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite(proj1 M),Fn in Look. destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT. subst pc ls rt.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry) in * end.
destruct(new_witness_database en mid tab (w2n total) cap v M Hp Range Al eq_refl eq_refl Bounds Call)
as(-> & (keys & nodes & order & Index) & Old).
set(b:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid)) in *.
assert(Mid:mapped mid) by(exact(mapped_preserved _ _ _ _ Call M)).
assert(IndexB:node_database_index b tab keys nodes order cap 0) by(apply(database_index_below_write mid b tab keys nodes order cap 0 Index);reflexivity).
assert(Slot:forall k w,k<>strlit "t" ->has_word s k w ->has_word b k w).
{ unfold has_word,b;cbn [set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(G:forall k,call_global_check k (preserves_key k 6)(function_body guestFn_htab_new)=true ->
FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k K;exact(full_globals_sound k _ (preserves_key_sound k 6) _ K en mid _ (proj1 M) Call). }
destruct(returned_database_fill b z tab keys nodes order cap total base st pad out a ret Mid IndexB
(Slot (strlit "n") total ltac:(discriminate) Nn) ltac:(unfold has_word,b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)
(Slot (strlit "slice_arr") base ltac:(discriminate) Base)
ltac:(rewrite(G (strlit "keccak_st") eq_refl);exact St)
ltac:(rewrite(G (strlit "keccak_pad") eq_refl);exact Pad)
ltac:(rewrite(G (strlit "mpt_hash_scratch") eq_refl);exact Out) As Ap S P O Lo (proj1 Bounds)
ltac:(change(cap<18446744073709551616);lia) Fill) as(Value & Saved & Final).
split;[exact Value|];split;[exact(eq_trans Saved(Old a Lo))|].
exists keys,nodes,order;apply(database_index_below_write z _ tab keys nodes order cap(w2n total) Final);reflexivity.
Qed.
End Qda3.

Module QbvB.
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
Import QN QT QU QQ QaNg Qa6J QaQA QaEd QcM Qbel QaM QaU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qcvk Qcvl QaNZ Qat Qad Qae QZ Qai5 QaW Qhl QN QaZ Qba.
Import Qda3 Qhv QaA Qag.
Theorem returned_witness_database {F}(s t:state 64 F)tab n base st pad out a ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "n")(n2w n) ->n<1073741824 ->has_word s(strlit "slice_arr")base ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
evaluate(function_body guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ memory t a=memory s a /\ exists cap keys nodes order,
2*n+2<=cap<=4294967296 /\ node_database_index t tab keys nodes order cap n.
Proof.
intros M Hp Range Al Nn Small Base St Pad Out As Ap S P O Lo Run.
change(evaluate(Dec(strlit "cap") One(panLang.Const(n2w 4))(Seq db_capacity db_tail),s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & z & [= <-] & Body & ->).
set(b:=set_var(strlit "cap")(ValWord(n2w 4))s) in *.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(db_capacity,b)) as[[r|]mid] eqn:Loop in Body.
{ injection Body as -> _;exact(False_rect _ (byte_flow_sound db_capacity eq_refl _ _ _ Loop)). }
rename Body into Tail.
assert(Slot:forall k w,k<>strlit "cap" ->has_word s k w ->has_word b k w).
{ unfold has_word,b;cbn [set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(witness_capacity_falls_through b mid n (Slot (strlit "n") _ ltac:(discriminate) Nn)
ltac:(unfold has_word,b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Small Loop) as(cap & Cp & Bounds & Count).
pose proof(read_only_sound(fun _=>false) (fun f H=>False_rect _ ltac:(discriminate H)) db_capacity eq_refl b mid None (proj1 M) Loop) as Data.
pose proof(f_equal fst Data) as Mem;change(memory mid=memory s) in Mem.
pose proof(f_equal snd Data) as G;change(globals mid=globals s) in G.
assert(Size:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w,N.mod_small by(change(n<18446744073709551616);lia);reflexivity).
destruct(returned_database_tail mid z tab cap (n2w n) base st pad out a ret (mapped_preserved _ _ _ _ Loop M)
ltac:(unfold heap_ptr_at;rewrite G;exact Hp) Range Al Cp Count
ltac:(unfold has_word;rewrite(framed_sound (strlit "slice_arr") db_capacity eq_refl b mid None Loop Logic.I);exact(Slot (strlit "slice_arr") _ ltac:(discriminate) Base))
ltac:(rewrite Size;exact Bounds) ltac:(rewrite G;exact St) ltac:(rewrite G;exact Pad) ltac:(rewrite G;exact Out) As Ap S P O Lo Tail)
as(V & Kept & keys & nodes & order & Idx).
split;[exact V|];split;[change(memory z a=memory s a);rewrite Kept,Mem;reflexivity|].
exists cap,keys,nodes,order;split;[exact Bounds|];rewrite Size in Idx.
apply(database_index_below_write z _ tab keys nodes order cap n Idx);reflexivity.
Qed.
End QbvB.

Module QbvC.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QaQA QaYJ QaXf Qtv Qacr Qfz Q0T.
Import QbcI Qbsc.
Import QY QJD Qci QJ Qai5.
Import QaWd.
Import alignment.
Import QbvB Qae Qad QaNg.
Theorem returned_stored_database {F}(s t:state 64 F)si off n tab st pad out a p ls rt ret:
mapped s ->has_word s(strlit "si")si ->gas_cell s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->
heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\memory t a=memory s a /\exists cap keys nodes order,2*n+2<=cap<=4294967296 /\node_database_index t tab keys nodes order cap n.
Proof.
intros M Si Cell Small Hp Range Al St Pad Out As Ap S P O Lo (vs & Args & Look & Fuel) Run.
cbn [witness_database_args extra.OPT_MMAP] in Args.
destruct(eval s(header_load(strlit "si")off)) as[arr|] eqn:A;[|discriminate Args].
destruct(scalar_load_word _ _ _ A) as(base & ->).
destruct(eval s(header_load(strlit "si")(off+8))) as[v|] eqn:B;[|discriminate Args];injection Args as <-.
destruct(scalar_load_word _ _ _ B) as(cnt & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w(off+8)) Si) B) as Match.
change(gas_cell s si(off+8)=panSem.Word cnt) in Match;rewrite Cell in Match;injection Match as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations)) in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst p ls rt.
lazymatch type of Run with evaluate(_,?entry)=_=>set(en:=entry) in * end.
exact(returned_witness_database en t tab n base st pad out a ret M Hp Range Al eq_refl Small eq_refl St Pad Out As Ap S P O Lo Run).
Qed.
End QbvC.

Module QaWe.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QaQA QaYJ QaXf Qtv Qacr Qfz Q0T.
Import QbcI Qbsc.
Import QY QJD Qci QJ Qai5.
Import QaWd.
Import alignment.
Import QbvB Qae Qad QaNg.
Import QbvC.
Import Q2a QbW Qay Qho QjE QaP QdT QaW Qg3.
Definition database_floor_table:=List.fold_left add_arena_routine (List.map strlit
["memzero";"keccak_f1600";"keccak_absorb_block";"keccak256"])table_floor_env.
Lemma database_return_floor {F}(s t:state 64 F)low ret:
mapped s ->allocated_through low(globals s) ->evaluate(function_body guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
allocated_through low(globals t).
Proof.
intros M Floor Run;refine(credit_check_sound _ (unrelated_heap_floor low) database_floor_table _
(function_body guestFn_nodedb_build) _ s t _ M Floor Run Logic.I).
- exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) _ _ (table_floor_env_sound low)).
- vm_compute;reflexivity.
Qed.
Definition database_workspace {F}(s:state 64 F)low st pad out:=
guest_arenas s /\allocated_through low(globals s) /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out).
Theorem database_workspace_return {F}(s t:state 64 F)low st pad out args p ls rt ret key:
mapped s ->database_workspace s low st pad out ->
QJ.entry_call s(strlit "nodedb_build")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
database_workspace (set_var key ret(set_locals(locals s)t)) low st pad out.
Proof.
intros M (A & Floor & St & Pad & Out) (vs & Args & L & _) Run.
rewrite(proj1 M) in L;pose proof(database_preserves_arenas vs p ls rt L (dec_clock s) t ret M A Run) as At.
pose proof L as D;unfold lookup_code in D;rewrite(proj2(proj2 database_declarations)) in D;destruct(_ && _)%bool in D;[|discriminate D].
injection D as P _ _;subst p.
assert(G:forall k,call_global_check k(preserves_key k 6)(function_body guestFn_nodedb_build)=true ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(full_globals_sound k _ (preserves_key_sound k 6) _ K (set_locals ls(dec_clock s)) t _ (proj1 M) Run). }
split;[exact At|];split;[exact(database_return_floor (set_locals ls(dec_clock s)) t low ret M Floor Run)|].
cbn [set_var set_locals globals].
rewrite(G (strlit "keccak_st") eq_refl),(G (strlit "keccak_pad") eq_refl),(G (strlit "mpt_hash_scratch") eq_refl);auto.
Qed.
End QaWe.

Module Qby5.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QaQA QaYJ QaXf Qtv Qacr Qfz Q0T.
Import QbcI Qbsc.
Import QY QJD Qci QJ Qai5.
Import QaWd.
Import alignment.
Import QbvB Qae Qad QaNg.
Import QbvC.
Import Q2a QbW Qay Qho QjE QaP QdT QaW Qg3.
Import QaWe.
Theorem database_record_frame {F}(s t:state 64 F)si off n low high st pad out key p ls rt ret:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=low ->w2n pad+136<=low ->w2n out+32<=low ->
QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
let b:=set_var key ret(set_locals(locals s)t) in
mapped b /\database_workspace b high st pad out /\
(forall a,low<=w2n a ->w2n a+8<=high ->memory b a=memory s a) /\
(forall k,k<>key ->FLOOKUP(locals b)k=FLOOKUP(locals s)k).
Proof.
intros M W Si V Small As Ap S P O Site Run b.
split;[exact(mapped_preserved _ _ _ _ Run M)|].
split;[exact(database_workspace_return s t high st pad out _ p ls rt ret key M W Site Run)|].
split.
- intros a L H;destruct W as((tab & fp & sp & (Hp & _) & Base & Limit & A & B & C & Al & _) & (hp & Ptr & End & Cap) & St & Pad & Out).
rewrite Hp in Ptr;injection Ptr as <-;apply aligned_iff in Al.
exact(proj1(proj2(returned_stored_database s t si off n tab st pad out a p ls rt ret M Si V Small Hp
(conj Base Cap) Al St Pad Out As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Site Run))).
- intros k Ne;unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qby5.

Module Qfj.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QaQA QaYJ QaXf Qtv Qacr Qfz Q0T.
Import QbcI Qbsc.
Import QY QJD Qci QJ Qai5.
Import QaWd.
Import alignment.
Import QbvB Qae Qad QaNg.
Import QbvC.
Import Q2a QbW Qay Qho QjE QaP QdT QaW Qg3.
Import QaWe.
Import Qby5 QAK Qez Qbc Qax.
Definition code_database_tail:=match database_call_site(strlit "codedb") with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example database_bindings_shape:database_call_site(strlit "nodedb")=
DecCall(strlit "nodedb")One(strlit "nodedb_build")(witness_database_args 40)
(DecCall(strlit "codedb")One(strlit "nodedb_build")(witness_database_args 56)code_database_tail).
Proof. reflexivity. Qed.
End Qfj.

Module QaGk.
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
Import QN QT QU QQ QaNg Qa6J QaQA QaEd QcM Qbel QaM QaU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Q7l Qad Qae QaP QjE QbW QdT QaW Qcu QaA QcD QZ Qat.
Import Qun Qah.
Import QiM QbT Qa1.
Definition old_cell_tail {F}(p:prog 64):=forall(s t:state 64 F)(a:word 64) ret,mapped s ->
allocated_through(w2n a+8)(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma allocate_field_tail {F} key size p:key<>strlit "heap_ptr" ->size<dimword 64 ->
@field_tail_safe F key p ->@old_cell_tail F(Seq(allocate_global_bytes key size)p).
Proof.
intros NotHeap Small Tail s t a ret M Floor E;destruct(returning_sequence (allocate_global_bytes key size) p s t ret eq_refl E) as(u & Do & End).
destruct Floor as(hp & Hp & Low & Hi).
destruct(allocate_global_layout s u key size hp (proj1 M) Hp Hi Small Do) as(Room & High & Al & G).
assert(New:allocated_through(w2n a+8)(globals u)).
{ exists(heap_next hp(n2w size));split;[rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence|lia]. }
rewrite(Tail u t a hp ret (mapped_preserved _ _ _ _ Do M) New
ltac:(rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence) Low Hi End).
exact(allocated_call_safe Global key (strlit "alloc") _ (or_intror eq_refl) s u a M (ex_intro _ hp(conj Hp(conj Low Hi))) Do).
Qed.
Lemma old_cell_field_tail {F} key p:@old_cell_tail F p ->@field_tail_safe F key p.
Proof. intros Tail s t a ptr ret M F0 K L Hi E;exact(Tail s t a ret M F0 E). Qed.
Lemma bind_field_table {F} key name sh args p:
call_global_check key(preserves_key key 6)(function_body guestFn_htab_new)=true ->
@field_tail_safe F key p ->@field_tail_safe F key(DecCall name sh(strlit "htab_new")args p).
Proof.
intros Check Tail s t a ptr ret M Floor K L Hi Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & tab & z & y & _ & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as P _ _;subst pc.
set(en:=set_locals ls(dec_clock s)) in *;set(b:=set_var name tab(set_locals(locals s)z)) in *.
pose proof(table_run_floor en z (function_body guestFn_htab_new) _ (w2n a+8) eq_refl M Floor Call (or_intror(ex_intro _ _ eq_refl))) as Fz.
pose proof(full_globals_sound key _ (preserves_key_sound key 6) _ Check en z _ (proj1 M) Call) as G.
change(memory y a=memory s a);rewrite(Tail b y a ptr ret (mapped_preserved _ en _ _ Call M) Fz
ltac:(change(FLOOKUP(globals z)key=Some(ValWord ptr));rewrite G;exact K) L Hi Body).
destruct Floor as(hp & Hp & Below & Cap);exact(constructor_heap_prefix en z hp _ M Hp Cap Call a Below).
Qed.
Definition root_binding:=match function_body guestFn_state_init with Seq _ (Seq _ (Seq _ (Seq _ p)))=>p|_=>panLang.Skip end.
Definition world_state_fields:=match root_binding with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Example world_state_unchanged_by_tables:List.forallb(entry_ok(strlit "ws")field_constructors)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem world_state_fields_preserve_input {F}:@field_tail_safe F(strlit "ws")world_state_fields.
Proof.
unfold world_state_fields,root_binding,function_body;cbn [guestFn_state_init body].
apply field_tail_sequence;[reflexivity|vm_compute;reflexivity|exact world_state_unchanged_by_tables|reflexivity|apply field_cell_store;reflexivity|].
apply bind_field_table;[reflexivity|].
apply field_tail_sequence;[reflexivity|vm_compute;reflexivity|exact world_state_unchanged_by_tables|reflexivity|apply field_cell_store;reflexivity|].
apply old_cell_field_tail;apply(allocate_field_tail (strlit "bs")80 block_state_fields);[discriminate|reflexivity|exact block_state_fields_preserve_input].
Qed.
End QaGk.

Module Qcjr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb.
Import QbQ Qbcu QaOK QaCQ QayJ Q3s Qlj Qajj QaZ QfP.
Import QaFh QaJP QZR QaDA Qayv Qbvd Qay Qe2.
Import Qcu.
Import Qh0 Qbpm.
Import QbPH Qbj4.
Import Qfo QgQ QaB Qa9.
Import lemmas.

Definition install_root_hash : prog 64 :=
DecCall (strlit "h") One (strlit "alloc") [panLang.Const (n2w 32)]
(Seq (copy_call (Var Local (strlit "h")) (Var Local (strlit "root_hash")) (panLang.Const(n2w 32)))
(panLang.Store (increment (strlit "nd") (n2w 24)) (Var Local(strlit "h")))).



Lemma install_root_hash_preserves {F} (s t:state 64 F) hp fp sp root a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "nd") root -> w2n a+8<=w2n hp -> a<>(root+n2w 24)%w ->
evaluate(install_root_hash,s)=(None,t) -> memory t a=memory s a.
Proof.
intros M P O Nd Below Away E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & u & [= <-] & L & Run & Body & ->).
rewrite (proj1 M) in L.
destruct(alloc_array_call (n2w 32) pc ls rt (dec_clock s) z hp fp sp v (proj1 M) P O L Run)
as (-> & Room & Pt & Ot & Mem).
destruct(seq_done _ _ _ _ Body) as (mid & Copy & Store).
set(start:=set_var (strlit "h") (ValWord hp) (set_locals (locals s) z)) in *.
assert(H:has_word start (strlit "h") hp) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:has_word start (strlit "nd") root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(C:code start=guest_table) by exact(proj1(mapped_preserved _ _ _ _ Run M)).
change(w2n hp+32<=w2n(heap_next hp (n2w 32))) in Room.
destruct(copy_call_range start mid (Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32)) hp 32 C H eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp (n2w 32)));lia) Copy) as (Loc & Preserve).
assert(R':has_word mid (strlit "nd") root) by (unfold has_word;rewrite Loc;exact R).
assert(H':has_word mid (strlit "h") hp) by (unfold has_word;rewrite Loc;exact H).
destruct(stored_word mid u _ (Var Local(strlit "h")) _ _ (increment_eval _ _ _ _ R') H' Store) as (_ & _ & Other).
change(memory u a=memory s a);rewrite Other by exact Away;rewrite Preserve by (left;exact Below).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qcjr.

Module Qcvm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb.
Import QbQ Qbcu QaOK QaCQ QayJ Q3s Qlj Qajj QaZ QfP.
Import QaFh QaJP QZR QaDA Qayv Qbvd Qay Qe2.
Import Qcu.
Import Qh0 Qbpm.
Lemma mpt_wrapper_heap {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->return_cell s (function_body guestFn__decode_witness_node_mpt) a (memory s a).
Proof.
intros M P O Fit Away v t E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (e & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (nd & z & _ & T & ->).
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [set_var set_locals code] in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply return_local_state in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact (witness_decoder_heap entry hp fp sp a M P O Fit Away _ _ Run) end.
Qed.

Lemma witness_node_old_heap {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M Ptr Ord E Fit Away.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L (proj2 (proj2 Ptr)) Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (e & y & _ & Body & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_mpt")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by (vm_compute;reflexivity).
assert (C:code start=guest_table) by exact (proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct (_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>pose proof(mpt_wrapper_heap entry hp fp sp a M Ptr Ord Fit Away _ _ Run) as Kept end.
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
apply return_local_state in Finish;subst endst.
change(memory done0 a=memory s a);rewrite Mem;exact Kept.
Qed.
End Qcvm.

Module Qbeo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb.
Import QbQ Qbcu QaOK QaCQ QayJ Q3s Qlj Qajj QaZ QfP.
Import QaFh QaJP QZR QaDA Qayv Qbvd Qay Qe2.
Import Qcu.
Import Qh0 Qbpm.
Import QbPH Qbj4.
Import Qcjr QaDD Qcvm QaxB.
Definition cache_if : prog 64 := If (Cmp NotEqual (Var Local(strlit "nd")) (panLang.Const(n2w 0))) install_root_hash panLang.Skip.
Lemma cache_return_cell {F} (s t:state 64 F) hp fp sp root a v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "nd") root -> w2n a+8<=w2n hp -> a<>(root+n2w 24)%w ->
evaluate(Seq cache_if (panLang.Return(Var Local(strlit "nd"))),s)=(Some(panSem.Return v),t) ->
memory t a=memory s a.
Proof.
intros M P O Nd Fit Away E.
assert(Fall:forall (u z:state 64 F) w,evaluate(cache_if,u)<>(Some(panSem.Return w),z)).
{ intros u z w R;exact(falls_through_sound cache_if eq_refl _ _ _ R). }
destruct(seq_return_after _ _ _ _ _ Fall E) as (mid & Prefix & Ret).
apply return_local_state in Ret;subst t;change(memory mid a=memory s a).
unfold cache_if in Prefix;rewrite evaluate_eqn in Prefix;cbn [evaluate_body] in Prefix.
destruct(eval s _) as [[[w]| | ]|];try discriminate Prefix;destruct(negb _).
- exact(install_root_hash_preserves s mid hp fp sp root a M P O Nd Fit Away Prefix).
- rewrite evaluate_eqn in Prefix;injection Prefix as <-;reflexivity.
Qed.

Theorem public_decoder_old_heap {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M P O E Fit Away.
assert(Low:w2n a<w2n fp) by (destruct O as (_ & A & B & _);lia).
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & empty & z & u & Args & L & Run & Rest & ->).
rewrite (proj1 M) in L.
assert(Pre:QpG.framed s (set_locals ls(dec_clock s)) hp fp sp)
by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(memeq_frame _ _ _ _ L s _ z hp fp sp empty Pre Run) as Post.
destruct(return_path_split _ (panLang.Return(panLang.Const(n2w 0))) _ _ _ _ eq_refl Rest) as [Early|DB].
- rewrite evaluate_eqn in Early;cbn [evaluate_body eval] in Early;destruct (_<=?_) in Early;try discriminate Early;injection Early as _ <-.
exact(proj2(proj2(proj1(proj2(proj2(proj2 Post))))) a Low).
- destruct(returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs1 & pc1 & ls1 & rt1 & r & looked & u1 & A1 & L1 & R1 & Next & ->).
cbn [set_var set_locals code] in L1;rewrite (proj1(proj1 Post)) in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(database_lookup_frame _ _ _ _ L1 s entry looked hp fp sp r Post R1) as PostDB end.
destruct PostDB as (M1 & O1 & P1 & Below & High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _ (proj1 M1) Next) as Decode end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Decode) as (vs2 & pc2 & ls2 & rt2 & nd & parsed & u2 & A2 & L2 & R2 & Cache & ->).
assert(D:FLOOKUP guest_table (strlit "_decode_witness_node")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L2;cbn [set_var set_locals code] in L2;rewrite (proj1 M1),D in L2;destruct (_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(node_entry:=entry) in R2 end.
pose proof(witness_node_old_heap node_entry parsed hp fp sp nd a M1 P1 O1 R2 Fit Away) as Keep.
destruct(witness_node_root node_entry parsed hp fp sp nd a M1 P1 O1 R2 Fit Away) as (root & next & -> & Other & H & Rise).
destruct(witness_node_restores node_entry parsed hp fp sp _ M1 P1 O1 R2) as (h & Pt & Ot).
unfold heap_mark in H;rewrite (proj1 Pt) in H;injection H as <-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Nd:has_word start (strlit "nd") root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(cache_return_cell start u2 h fp sp root a v (mapped_preserved _ _ _ _ R2 M1) Pt Ot Nd ltac:(lia) Other Cache) as End.
change(memory u2 a=memory s a);rewrite End;change(memory parsed a=memory s a);rewrite Keep;exact(proj2(proj2 Below) a Low).
Qed.


Import lemmas.
End Qbeo.

Module QbaX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb.
Import QbQ Qbcu QaOK QaCQ QayJ Q3s Qlj Qajj QaZ QfP.
Import QaFh QaJP QZR QaDA Qayv Qbvd Qay Qe2.
Import Qcu.
Import Qh0 Qbpm.
Import QbPH Qbj4.
Import Qcjr QaDD Qcvm QaxB.
Import Qbeo QjE QaP Qb1J QbW QdT QZ Qad.
Theorem public_decoder_heap_floor {F} (s t:state 64 F) hp fp sp v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
allocated_through(w2n hp)(globals t).
Proof.
intros M P O E.
assert(Fit:w2n(n2w 0:word 64)+8<=w2n hp) by(destruct O as(L & _);change(2701131776<=w2n hp) in L;change(8<=w2n hp);lia).
assert(Away:(n2w 0:word 64)<>(n2w 0+n2w 24)%w) by discriminate.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & empty & z & u & Args & L & Run & Rest & ->).
rewrite (proj1 M) in L.
assert(Pre:QpG.framed s (set_locals ls(dec_clock s)) hp fp sp)
by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(memeq_frame _ _ _ _ L s _ z hp fp sp empty Pre Run) as Post.
destruct(return_path_split _ (panLang.Return(panLang.Const(n2w 0))) _ _ _ _ eq_refl Rest) as [Early|DB].
- rewrite evaluate_eqn in Early;cbn [evaluate_body eval] in Early;destruct (_<=?_) in Early;try discriminate Early;injection Early as _ <-.
destruct Post as(_ & Os & (Hz & _) & _);exists hp;split;[exact Hz|destruct Os as(_ & Cap & _);split;[lia|exact Cap]].
- destruct(returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs1 & pc1 & ls1 & rt1 & r & looked & u1 & A1 & L1 & R1 & Next & ->).
cbn [set_var set_locals code] in L1;rewrite (proj1(proj1 Post)) in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(database_lookup_frame _ _ _ _ L1 s entry looked hp fp sp r Post R1) as PostDB end.
destruct PostDB as (M1 & O1 & P1 & Below & High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _ (proj1 M1) Next) as Decode end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Decode) as (vs2 & pc2 & ls2 & rt2 & nd & parsed & u2 & A2 & L2 & R2 & Cache & ->).
assert(D:FLOOKUP guest_table (strlit "_decode_witness_node")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L2;cbn [set_var set_locals code] in L2;rewrite (proj1 M1),D in L2;destruct (_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(node_entry:=entry) in R2 end.
destruct(witness_node_root node_entry parsed hp fp sp nd (n2w 0) M1 P1 O1 R2 Fit Away) as (root & next & -> & Other & H & Rise).
destruct(witness_node_restores node_entry parsed hp fp sp _ M1 P1 O1 R2) as (h & Pt & Ot).
unfold heap_mark in H;rewrite (proj1 Pt) in H;injection H as <-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Floor:allocated_through(w2n hp)(globals start)).
{ exists h;split;[exact(proj1 Pt)|destruct Ot as(_ & Cap & _);split;[exact Rise|exact Cap]]. }
exact(table_run_floor start u2 (Seq cache_if(panLang.Return(Var Local(strlit "nd")))) _ (w2n hp) eq_refl (mapped_preserved _ node_entry _ _ R2 M1) Floor Cache (or_intror(ex_intro _ _ eq_refl))).
Qed.
End QbaX.

Module QkW.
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
Import QN QT QU QQ QaNg Qa6J QaQA QaEd QcM Qbel QaM QaU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Q7l Qad Qae QaP QjE QbW QdT QaW Qcu QaA QcD QZ Qat.
Import Qun Qah.
Import QiM QbT Qa1.
Import QaGk Qbeo QbaX Qay QaI Q2a Qax QbyG Qba.
Definition world_entry_tail {F}(p:prog 64):=forall(s t:state 64 F)a ptr ret,mapped s ->guest_arenas s ->
sourceBase<=w2n a ->allocated_through(w2n a+8)(globals s) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ptr) ->
w2n a+8<=w2n ptr ->w2n ptr<=w2n heap_limit ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Example decoder_keeps_ws:
List.forallb(entry_ok(strlit "ws")outside_state_init)(functions guestAst)=true /\
keeps_key(strlit "ws")outside_state_init(function_body guestFn_decode_witness_to_mpt)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma decoded_world_entry {F}:@world_entry_tail F root_binding.
Proof.
intros s t a ptr ret M (hp & fp & sp & P & O) Base Floor Ws L Hi Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & v & mid & z & _ & Look & Call & Body & ->).
assert(D:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry) in * end.
lazymatch type of Body with evaluate(_,?zz)=_=>set(b:=zz) in * end.
destruct Floor as(h & H & Fit & Cap);rewrite(proj1 P) in H;injection H as <-.
destruct(public_decoder_heap_floor en mid hp fp sp v M P O Call) as(next & Hn & Ge & Top).
assert(Not:a<>(n2w 0+n2w 24)%w) by(intro Eq;rewrite Eq in Base;change(2701131776<=24) in Base;lia).
pose proof(public_decoder_old_heap en mid hp fp sp v a M P O Call Fit Not) as Saved.
destruct decoder_keeps_ws as(Closed & Check).
pose proof(run_keeps_key _ _ Closed (_,en) (proj1 M) Check _ _ Call) as G.
change(memory z a=memory s a);rewrite(world_state_fields_preserve_input b z a ptr ret (mapped_preserved _ en _ _ Call M)
ltac:(exists next;split;[exact Hn|lia]) ltac:(change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ptr));rewrite G;exact Ws) L Hi Body);exact Saved.
Qed.
Lemma world_entry_store {F} w e tail:w2n w<128 ->@world_entry_tail F tail ->
@world_entry_tail F(Seq(Store(global_field(strlit "ws")w)e)tail).
Proof.
intros Small Next s t a ptr ret M A Base Floor Ws L Hi E.
set(h:=Store(global_field(strlit "ws")w)e) in *.
destruct(returning_sequence h tail s t ret eq_refl E) as(u & Put & End).
destruct(store_keeps_bindings _ _ _ _ Put) as(_ & G).
assert(Au:guest_arenas u) by(destruct A as(hp & fp & sp & P & Ord);exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact P|exact Ord]).
rewrite(Next u t a ptr ret (mapped_preserved _ _ _ _ Put M) Au Base ltac:(rewrite G;exact Floor) ltac:(rewrite G;exact Ws) L Hi End).
exact(field_cell_store (strlit "ws") w e Small s u a ptr M Floor Ws L Hi Put).
Qed.
Theorem state_init_preserves_input {F}(s t:state 64 F)a ret:
mapped s ->guest_arenas s ->sourceBase<=w2n a ->allocated_through(w2n a+8)(globals s) ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M A Base Floor Run.
destruct(returning_sequence (allocate_global_bytes(strlit "ws")40) _ s t ret eq_refl Run) as(u & Alloc & Tail).
destruct Floor as(hp & Hp & Low & Hi).
destruct(allocate_global_layout s u _ 40 hp (proj1 M) Hp Hi eq_refl Alloc) as(Room & High & Al & G).
assert(Au:guest_arenas u) by(exact(allocate_world_state s u M A Alloc)).
assert(Next:@world_entry_tail F(Seq(Store(global_field(strlit "ws")(n2w 0))(Var Local(strlit "nodedb")))
(Seq(Store(global_field(strlit "ws")(n2w 8))(Var Local(strlit "state_root")))
(Seq(Store(global_field(strlit "ws")(n2w 16))(Var Local(strlit "codedb")))root_binding)))) by(repeat apply world_entry_store;try reflexivity;exact decoded_world_entry).
rewrite(Next u t a hp ret (mapped_preserved _ _ _ _ Alloc M) Au Base ltac:(exists(heap_next hp(n2w 40));split;[rewrite G,!FLOOKUP_UPDATE;reflexivity|lia])
ltac:(rewrite G,!FLOOKUP_UPDATE;reflexivity) Low Hi Tail).
exact(allocated_call_safe Global (strlit "ws")(strlit "alloc") _ (or_intror eq_refl) s u a M (ex_intro _ hp(conj Hp(conj Low Hi))) Alloc).
Qed.
End QkW.

Module Qbsd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmI QVi Qex QaM9 Qhb Qmj QaL QJ QN QU QT Qaj QaC Qaq Qa8 QaU QZ QaI QaB QjY QQ Qhe QkE QbM QY Qkk QvM Qau QhS.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma fallthrough_raise_guard {F} g tag e (s t:state 64 F):
evaluate(If g (Raise tag e) panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s g) as [[[w]|vs|nm vs]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn [evaluate_body];[|congruence].
destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_ && _)%bool;discriminate.
Qed.

Definition child_depth_check:=match function_body guestFn_start_child with Dec _ _ _ (Seq _ (Seq g _))=>g|_=>panLang.Skip end.
Definition open_child_call:prog 64:=panLang.Call (Some(None,None))(strlit "frame_open")[Var Local(strlit "cm");Var Local(strlit "kind")].
Definition child_after_prelude:=Seq child_depth_check (Seq panLang.Skip (Seq open_child_call after_open)).



Import Qc6 Qkk.
End Qbsd.

Module Qq3.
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
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import Qc6.
Import Ql8 Qcm.
Import Qw0 QjD Ql5 QlD Qbo QbK Qno QJ Qau.
Import QcX Qnz.
Import QV4.
Import Qag.
Fixpoint is_raise_guard (p:prog 64):bool:=match p with
|panLang.Skip|Raise _ _=>true|If _ l r=>is_raise_guard l && is_raise_guard r|_=>false end.
Lemma raise_guard_completed {F} p:is_raise_guard p=true ->forall(s t:state 64 F) r,
evaluate(p,s)=(r,t) ->completed r ->r=None /\t=s.
Proof.
induction p;cbn [is_raise_guard];intros H st t r E Good;try discriminate H.
- rewrite evaluate_eqn in E;injection E as <- <-;auto.
- apply andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as[[[w]| | ]|];try solve[injection E as <- <-;destruct Good as[Bad|[x Bad]];discriminate Bad].
destruct(negb _);[exact(IHp1 A _ _ _ E Good)|exact(IHp2 B _ _ _ E Good)].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(FLOOKUP _ _),(eval st e);try destruct(_ && _)%bool;injection E as <- <-;destruct Good as[Bad|[x Bad]];discriminate Bad.
Qed.
Lemma after_raise_guards {F} p q(s t:state 64 F) ret:is_raise_guard p=true ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->evaluate(q,s)=(Some(panSem.Return ret),t).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[r|] u] eqn:Body.
- injection E as -> ->;destruct(raise_guard_completed p H _ _ _ Body (or_intror(ex_intro _ ret eq_refl))) as(Bad & _);discriminate.
- destruct(raise_guard_completed p H _ _ _ Body (or_introl eq_refl)) as(_ & ->);exact E.
Qed.
Lemma raise_guard_passed {F} p q(s t:state 64 F) ret:is_raise_guard p=true ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->evaluate(p,s)=(None,s).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[o|]u] eqn:B.
- injection E as -> ->;destruct(raise_guard_completed p H _ _ _ B (or_intror(ex_intro _ ret eq_refl))) as(Bad & _);discriminate.
- destruct(raise_guard_completed p H _ _ _ B (or_introl eq_refl)) as(_ & ->);reflexivity.
Qed.
Definition create_deposit_tail:=match function_body guestFn_create_finish with
|Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ q)))=>q|_=>panLang.Skip end.
End Qq3.

Module QbaY.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qez QAK Qax Qaa Qk2 Qab QoH Qbc Qbq.
Import QaIu QY Qci QJD Qdb.
Import QaIv Qbsd Qaj Qq3 QlI.


Definition payload_gas_suffix := match headers_after with
|Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ (Seq _ (Seq _ (Seq _ tail))))))=>tail|_=>panLang.Skip end.


Definition array_suffix {F}(a b:prog 64)(s:state 64 F) p u:
code s=guest_table -> excludes_site transaction_array_mark outside_array_callers a=true ->
reached(Seq a b)s p u -> transaction_array_mark p=true ->
exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros C X Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ array_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.












Lemma guard_zero_on_fallthrough {F} g tag arg (s t:state 64 F):
evaluate(If g (Raise tag arg) panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as[[[w]| | ]|];try discriminate E.
destruct(bool_decide(w=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;subst;reflexivity|].
cbn [negb] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_ && _)%bool;discriminate E.
Qed.
End QbaY.

Module QwF.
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
Import QN QT QU QQ QaNg Qa6J QaQA QaEd QcM Qbel QaM QaU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Q7l Qad Qae QaP QjE QdT QaW Qcu QaA QcD QZ Qat.
Import Qun Qah.
Import QiM QbT Qa1.
Import QaGk Qbeo QbaX Qay QaI Q2a Qax QbyG Qba.
Import Qab QkW Qb1J QaL Qeo Qb6 Qbu Qag QJ QbW.
Definition public_root_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition block_setup_env(f:funname):=sstore_effects f ||setup_arena_env f.
Lemma block_setup_env_sound {F}:@arena_env F block_setup_env.
Proof. intros f H;unfold block_setup_env in H;apply orb_true_iff in H as[V|V];[exact(sstore_effects_sound f V)|exact(setup_arena_checked f V)]. Qed.
Theorem state_init_allocation_floor {F}(s t:state 64 F)low ret:
mapped s ->guest_arenas s ->allocated_through low(globals s) ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
guest_arenas t /\allocated_through low(globals t).
Proof.
intros M A Floor Run;split.
- exact(arena_check_sound _ block_setup_env_sound (function_body guestFn_state_init) ltac:(vm_compute;reflexivity) s t _ M A Run Logic.I).
- set(root:=function_body guestFn_state_init) in *.
assert(Q:prefix_target public_root_mark [] root=Some root_binding) by reflexivity.
destruct(checked_prefix_path _ _ _ _ Q root s s t ret (reached_root _ _) Run) as(b & last & Trace & Site & Loc & E).
destruct(before_mark_state _ _ _ _ _ Trace) as(pre & Cut & Data).
set(prefix:=before_mark public_root_mark root) in *.
pose proof(table_run_floor s pre prefix _ low ltac:(vm_compute;reflexivity) M Floor Cut (or_introl eq_refl)) as F0.
pose proof(arena_check_sound _ setup_arena_checked prefix ltac:(vm_compute;reflexivity) s pre _ M A Cut Logic.I) as Ap.
pose proof(f_equal snd Data) as G;change(globals pre=globals b) in G.
destruct Ap as(hp & fp & sp & Ptr & Ord);unfold arena_pointers in Ptr;rewrite G in Ptr,F0.
destruct F0 as(h & H & Bound & Cap);rewrite(proj1 Ptr) in H;injection H as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Trace _ _ E) as(z & Whole & Keep);rewrite Run in Whole;injection Whole as <-.
pose proof(f_equal snd Keep) as EndG;change(globals t=globals last) in EndG;rewrite EndG.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & mid & end_ & _ & Look & Call & Body & ->).
pose proof(path_mapped _ _ _ _ M Site) as Mb.
assert(D:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry) in * end.
destruct(public_decoder_heap_floor en mid hp fp sp v Mb Ptr Ord Call) as(h & Hp & Lo & Top).
lazymatch type of Body with evaluate(_,?st)=_=>set(b1:=st) in * end.
assert(Available:allocated_through low(globals b1)) by(exists h;split;[exact Hp|lia]).
exact(table_run_floor b1 end_ world_state_fields _ low ltac:(vm_compute;reflexivity) (mapped_preserved _ en _ _ Call Mb) Available Body (or_intror(ex_intro _ _ eq_refl))).
Qed.
End QwF.

Module QeD.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QaQA QaYJ QaXf Qtv Qacr Qfz Q0T.
Import QbcI Qbsc.
Import QY QJD Qci QJ Qai5.
Import QaWd.
Import alignment.
Import QbvB Qae Qad QaNg.
Import QbvC.
Import Q2a QbW Qay Qho QjE QaP QdT QaW Qg3.
Import QaWe.
Import Qby5 QAK Qez Qbc Qax.
Import Qfj QkW Qau Qa1 QbaY QG.
Definition after_state_setup:=match code_database_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition state_setup_args:=[Var Local(strlit "nodedb");header_load(strlit "parent")32;Var Local(strlit "codedb")].
Example state_setup_shape:code_database_tail=Seq(discard "state_init" state_setup_args)after_state_setup.
Proof. reflexivity. Qed.
Import QwF.
End QeD.

Module QcA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 QG Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Example initialized_tail_parent:sole_parent tail_marker init_and_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example initialize_then_tail_shape:
init_and_tail=Seq(Call(Some(None,None))(strlit "state_init")state_setup_args)initialized_attempt_tail.
Proof. reflexivity. Qed.
Lemma returned_discard_has_clock {F} f args (s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Local Opaque initialized_attempt_tail init_and_tail guest_table evaluate.
End QcA.

Module Qdi.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdn QaJ QaS Q9S QcB QKs Qaa7 Qau QaD Qbx QlX Qdu Qac QU Qat QcH QcA QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem fresh_record_geometry {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QcB.fresh_tx_call s ->
evaluate(QcB.fresh_tx_call,s)=(None,t) ->
exists base stop,88<=w2n base /\ w2n(heap_next base(n2w 72))=w2n base+72 /\ FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
heap_ptr_at t stop /\aligned 3 stop /\w2n base+72<=w2n stop<=w2n heap_limit /\
records_in_order t base (heap_next base(n2w 72)) stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(fresh_tx_site_heap start s QcB.fresh_tx_call M B eq_refl Site) as(base & Ptr & Low & Fit & Al).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some []=Some vs) in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(heap_transaction_record_tables st u base v Ms Ptr (conj Low Fit) Exec) as(Ts & stop & H & A & R & Rows) end.
exists base,stop;split;[unfold sourceBase in Low;lia|split].
- change 72 with (8*9);apply aligned_heap_next_words;[apply aligned_w2n in Al;exact Al|change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia].
- split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]].
exact(records_ignore_locals u (set_locals(locals s)u) _ _ _ _ eq_refl Rows).
Qed.

Lemma ordered_row_member {F}(s:state 64 F) owner lo hi rows row:
List.In row rows -> records_in_order s owner lo hi rows ->
exists tab stop,w2n lo<=w2n tab /\stored_record_table s owner tab stop row /\w2n stop<=w2n hi.
Proof.
revert lo;induction rows as[|r rs IH];intros lo Mem Rows;[contradiction|].
destruct Rows as(tab & stop & L & Table & End & More).
destruct Mem as[<-|InTail];[exists tab,stop;auto|].
destruct(IH stop InTail More)as(q & last & Next & Own & Bound).
destruct Table as(_ & Size & _);exists q,last;split;[lia|auto].
Qed.
End Qdi.

Module Qhp.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qjb Qeb Qb9.


Import Qnm Qbx.
Import Qdu QaA.
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qbp QcI Qa0 QlX QcZ Qdi QaS Qbm.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
Definition system_ext_tail:=local_tail system_after_new.
Definition path_after_ext:=spine_route system_route_mark system_ext_tail.
Example system_prefix_to_out:unique_route(seq_second::binding_tail::path_after_ext)system_route_mark system_body system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma ext_return_mark {F}(ex ef:state 64 F) target ev:
code ex=guest_table ->has_word ex(strlit "addr")target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
exists mark done_,has_word mark(strlit "addr")target /\state_frame mark=state_frame ex /\
evaluate(mark_read_call 8 "addr",mark)=(None,done_) /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),done_)=(Some(panSem.Return value),result).
Proof.
intros Cex A Call.
assert(Get:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One))) by(vm_compute;reflexivity).
assert(Opt:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One))) by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail(function_body guestFn_ext_code_of)),ex)=(Some(panSem.Return ev),ef)) in Call.
destruct(unary_return_entry ex ef _ _ _ _ _ _ _ target ev ltac:(rewrite Cex;exact Get) A Call)
as(get & gf & gv & B & G & Call2).
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(function_body guestFn_get_account)),get)=(Some(panSem.Return gv),gf)) in Call2.
assert(Cget:code get=guest_table) by(change(code(state_frame get)=guest_table);rewrite G;exact Cex).
destruct(unary_return_entry get gf _ _ _ _ _ _ _ target gv ltac:(rewrite Cget;exact Opt) B Call2)
as(mark & fin & rv & K & Entry & Body).
rewrite(proj1 installed_account_marks) in Body.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body) as(done_ & Mark & Tail).
exists mark,done_;split;[exact K|split;[now rewrite Entry,G|split;[exact Mark|eauto]]].
Qed.

Theorem reached_system_first_read_target {F}(start wrapper:state 64 F):
code start=guest_table ->reached QG.entry_call start system_route wrapper ->
exists sys mid ex ef target ev mark after,
reached QG.entry_call start system_body sys /\follows_route(seq_second::binding_tail::path_after_ext)system_body sys system_route wrapper /\evaluate(QlX.fresh_tx_call,sys)=(None,mid) /\
state_frame ex=state_frame mid /\evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
has_word sys(strlit "target")target /\has_word mark(strlit "addr")target /\state_frame mark=state_frame mid /\evaluate(mark_read_call 8 "addr",mark)=(None,after) /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return value),result).
Proof.
intros C Site;destruct(recover_route _ _ _ _ _ _ system_prefix_to_out C Site)as(sys & At & Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::path_after_ext)
(Seq QlX.fresh_tx_call system_after_new)sys system_route wrapper)in Steps.
destruct Steps as(b & mid & [= <-] & First & q & z & [= <-] & Binding & Rest).
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]system_ext_tail)
mid system_ext_tail z)in Binding.
assert(Cm:code mid=guest_table)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(path_code _ _ C _ _ At))end).
assert(Decl:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_ && _)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(shaped_one target_arg (eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
destruct(ext_return_mark entry fin target v Cm eq_refl E)as(mark & after & K & Same & Mark & Tail);
exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:has_word sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold has_word;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;assumption.
Qed.
End Qhp.

Module Qb7.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qjb Qeb Qb9.


Import Qnm Qbx.
Import Qdu QaA.
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QlX QQ9 Qq5.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import Qj3 Qao.
Definition block_lookup_tail:=after_account_mark pre.
Definition after_block_read:=match block_lookup_tail with DecCall _ _ _ _ (Seq _ (Seq _ tail))=>tail|_=>Skip end.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
End Qb7.

Module Qtn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Lemma block_read_keys name: name=strlit "ts" \/name=strlit "bs" ->
forallb(Qah.entry_ok name setter_member)(functions guestAst)=true /\
keeps_key name setter_member(function_body guestFn_record_pre_state_read)=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.
Theorem owned_block_read_frame {F}(s t:state 64 F)owner tab heap key ret owns:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->leaf_table_slot s owner 72 tab ->has_word s(strlit "addr")key ->
owned_heap_table s heap tab 20 24 (separated_segments owns tab 24) ->
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) ->
(forall a,query_words key 20 a ->exists base bytes,owns base bytes /\contained_word base bytes a) ->
w2n key+20<=dimword 64 ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n tab ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\owned_heap_table t stop tab 20 24 (separated_segments owns tab 24)) /\
(forall name,name=strlit "ts" \/name=strlit "bs" ->FLOOKUP(globals t)name=FLOOKUP(globals s)name) /\
forall base bytes a,owns base bytes ->contained_word base bytes a ->memory t a=memory s a.
Proof.
intros M Bs Slot Key Owned Ranges Query Fit Hp Al Limit Tab Run.
destruct(returning_block_mark s t owner tab ret (proj1 M) Bs Slot Run)as(en & fin & v & actual & Entry & Exit & A & T & K & V & Body).
unfold has_word in Key,A;rewrite Key in A;injection A as <-.
assert(Start:mapped en /\heap_ptr_at en heap /\owned_heap_table en heap tab 20 24 (separated_segments owns tab 24)).
{ change(mapped(state_frame en) /\heap_ptr_at(state_frame en)heap /\owned_heap_table(state_frame en)heap tab 20 24 (separated_segments owns tab 24));rewrite Entry;auto. }
destruct Start as(Me & H & In).
destruct(insert_around_segments en fin tab heap key (n2w 1)v 20 24 3 owns In Ranges Query Fit H Al Limit Tab ltac:(unfold table_key_width;lia) eq_refl Me T K V Body)as(Post & Keep).
split.
- destruct Post as(stop & Ptr & Align & Growth & Table);exists stop;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Growth|change(owned_heap_table(state_frame t)stop tab 20 24 (separated_segments owns tab 24));rewrite Exit;exact Table]]].
- split.
+ intros name N;destruct(block_read_keys name N)as(Closed & Safe);exact(run_keeps_key name setter_member Closed (function_body guestFn_record_pre_state_read,s) (proj1 M) Safe _ _ Run).
+ intros b n a Seg Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Keep b n a Seg Cell).
Qed.

Lemma protected_transaction_row {F}(s t:state 64 F)owner tab stop row (heap:word 64) (owns:word 64 ->N ->Prop):
memaddrs t=memaddrs s -> stored_record_table s owner tab stop row ->record_offset row+8<=72 ->
owns owner 72 ->owns tab 88 ->
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) ->
(forall base bytes a,owns base bytes ->contained_word base bytes a ->memory t a=memory s a) ->
stored_record_table t owner tab stop row.
Proof.
intros Dom (Slot & Fit & Empty) Small Own Header Ranges Keep.
destruct(Ranges _ _ Own)as(_ & _ & Bound);destruct(Ranges _ _ Header)as(_ & _ & BoundTab).
split;[split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite(Keep owner 72 _ Own);[exact(proj2 Slot)|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt heap);lia);lia]]|split;[exact Fit|]].
apply(empty_header_transport s t stop stop tab _ _ _ Empty (N.le_refl _) Dom).
intros off Sm;unfold gas_cell;apply(Keep tab 88 _ Header);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt heap);lia);lia.
Qed.
End Qtn.

Module QbcJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qh0 Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import Qn9.
Section Target.
Variable ptr:word 64.
Variable pos:N.
Hypothesis Pos:pos+8<=176.
Definition target_fact {F}(paid:bool)(s:state 64 F) msg:=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\ has_word s(strlit "target")ptr /\
(paid=true ->gas_cell s msg pos=panSem.Word ptr).
Definition target_phase {F} paid ds p:=forall(s last:state 64 F) msg,target_fact paid s msg ->
follows_route ds p s system_route last ->target_fact true last msg.
Definition target_effect {F} paid next p:=forall(s t:state 64 F) msg,target_fact paid s msg ->evaluate(p,s)=(None,t) ->target_fact next t msg.
Lemma target_sequence {F} paid next a b ds:a<>b ->@target_effect F paid next a ->
@target_phase F next ds b ->@target_phase F paid (seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact (q & u & [= <-] & Edge & Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma target_written {F} paid next s t msg off rhs:
target_fact paid (s:state 64 F) msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->gas_cell t msg pos=panSem.Word ptr) ->target_fact next t msg.
Proof.
intros(Map & M & Region & Target & _) W Keep;destruct(store_keeps_bindings _ _ _ _ W) as(L & G).
split;[eapply mapped_preserved;eassumption|split;[unfold has_word;rewrite L;exact M|split;[exact(region_globals s t msg G Region)|split;[unfold has_word;rewrite L;exact Target|exact Keep]]]].
Qed.
Lemma before_target_store {F} off rhs:@target_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros s t msg H W;eapply target_written;[exact H|exact W|discriminate]. Qed.
Lemma target_write {F}:@target_effect F false true(Store(increment(strlit "m")(n2w pos))(Var Local(strlit "target"))).
Proof.
intros s t msg H W;eapply target_written;[exact H|exact W|intro _H].
exact(proj1(proj2(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ (proj1(proj2 H))) (proj1(proj2(proj2(proj2 H))) : eval s(Var Local(strlit "target"))=Some(ValWord ptr)) W))).
Qed.
Lemma later_target_store {F} off e:pos<off<176 ->@target_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply target_written;[exact H|exact W|intro _H].
destruct H as(Map & M & (hp & fp & sp & Ptr & Ord & End) & _ & Gas).
specialize(Gas eq_refl);unfold gas_cell in Gas|-*;rewrite <-Gas.
assert(Fit:w2n msg+176<=dimword 64) by(pose proof(w2n_lt hp);lia).
apply(store_above s t _ _ (msg+n2w off)%w (w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) W).
rewrite frame_slot_offset by lia;lia.
Qed.
Lemma target_skip {F}:@target_effect F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as <-;exact H. Qed.
Lemma target_end {F}:@target_phase F true [] system_route.
Proof. intros s last msg H (_ & <-);exact H. Qed.
Lemma target_table {F} key args b ds:key<>strlit "m" ->key<>strlit "target" ->b<>function_body guestFn_htab_new ->
@target_phase F true ds b ->@target_phase F true (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Nt Dist More s last msg (Map & M & (hp & fp & sp & Ptr & Ord & End) & Target & Paid) (q & u & [= <-] & Edge & Steps).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);
pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w pos)%w L Map B)) as Frame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
eapply More;[|exact Steps];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Target]|].
intro _H;unfold gas_cell;cbn [set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.

End Target.
Ltac install_target_field :=

repeat first [apply target_end|
eapply target_sequence;[discriminate|first[apply target_write|apply before_target_store|apply later_target_store;first[split;reflexivity|apply N.leb_le;reflexivity]|apply target_skip]|]|
eapply target_table;[apply N.leb_le;reflexivity|discriminate|discriminate|discriminate| ]] .

Lemma installed_operand_fields {F} ptr : @target_phase ptr 24 F false system_field_steps system_fields.
Proof. install_target_field. Qed.
Lemma installed_code_fields {F} ptr : @target_phase ptr 104 F false system_field_steps system_fields.
Proof. install_target_field. Qed.
End QbcJ.

Module Qve.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qh0 Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import Qn9.
Import QbcJ.
Section Target.
Variable ptr:word 64.
Definition target_fact {F}:= @QbcJ.target_fact ptr 24 F.
Definition target_phase {F}:= @QbcJ.target_phase ptr 24 F.
Definition target_effect {F}:= @QbcJ.target_effect ptr 24 F.
Lemma target_sequence {F} paid next a b ds:a<>b ->@target_effect F paid next a ->
@target_phase F next ds b ->@target_phase F paid (seq_second::ds)(Seq a b).
Proof. apply QbcJ.target_sequence;try (apply N.leb_le;reflexivity). Qed.
Lemma target_written {F} paid next s t msg off rhs:
target_fact paid (s:state 64 F) msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->gas_cell t msg 24=panSem.Word ptr) ->target_fact next t msg.
Proof. apply QbcJ.target_written;try (apply N.leb_le;reflexivity). Qed.
Lemma before_target_store {F} off rhs:@target_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. apply QbcJ.before_target_store;try (apply N.leb_le;reflexivity). Qed.
Lemma target_write {F}:@target_effect F false true(Store(increment(strlit "m")(n2w 24))(Var Local(strlit "target"))).
Proof. apply QbcJ.target_write;try (apply N.leb_le;reflexivity). Qed.
Lemma later_target_store {F} off e:24<off<176 ->@target_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof. apply QbcJ.later_target_store;try (apply N.leb_le;reflexivity). Qed.
Lemma target_skip {F}:@target_effect F true true panLang.Skip.
Proof. apply QbcJ.target_skip;try (apply N.leb_le;reflexivity). Qed.
Lemma target_end {F}:@target_phase F true [] system_route.
Proof. apply QbcJ.target_end;try (apply N.leb_le;reflexivity). Qed.
Lemma target_table {F} key args b ds:key<>strlit "m" ->key<>strlit "target" ->b<>function_body guestFn_htab_new ->
@target_phase F true ds b ->@target_phase F true (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof. apply QbcJ.target_table;try (apply N.leb_le;reflexivity). Qed.

Lemma installed_target_fields {F}:@target_phase F false system_field_steps system_fields.
Proof. apply QbcJ.installed_operand_fields. Qed.
End Target.
End Qve.

Module Qby6.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qgg Qac QJ QaL.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint init_falls_through(p:prog 64):bool:=match p with
|Seq a b=>init_falls_through a && init_falls_through b|While _ b=>init_falls_through b
|StoreByte _ _=>true|_=>all_returns(fun _=>false)p end.
Lemma init_no_return {F} p:init_falls_through p=true ->@return_spec F(fun _=>False)p.
Proof.
induction p;try solve[intro H;lazymatch goal with |- return_spec _ ?q=>exact(@all_returns_sound F (fun _=>false)(fun _=>False)ltac:(intros x K;discriminate K)q H)end].
- intros _ st0 t v E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate.
- cbn[init_falls_through];intros H s t v E;apply andb_true_iff in H as(A & B);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[[r|]u]eqn:R;[injection E as -> ->;exact(IHp1 A s t v R)|exact(IHp2 B u t v E)].
- intro H;exact(while_return_spec _ _ _ (IHp H)).
Qed.
Fixpoint initializer_target(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Seq a b=>if init_falls_through a then initializer_target mark b else None
|Dec _ _ _ b=>initializer_target mark b|_=>None end.
Theorem initializer_target_path {F} mark p target:initializer_target mark p=Some target ->
forall root(start s t:state 64 F) ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path mark target u p s /\reached root start target u /\evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st t ret At Run;cbn [initializer_target]in Check;
match type of Check with context[if ?x then _ else _]=>destruct x eqn:Marked end;
try solve[injection Check as <-;exists st,t;split;[apply at_mark;exact Marked|auto]|discriminate Check].
- pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[v|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as -> _.
destruct(IHp Check root start _ z ret (reached_child _ _ _ _ _ _ At (dec_run _ _ _ _ _ _ V Shape)) Body)as(u & last & Path & R & B).
exists u,last;split;[eapply after_dec;eassumption|auto].
- destruct(init_falls_through p1)eqn:A;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]v]eqn:E;[injection Run as -> ->;exfalso;exact(init_no_return p1 A st t ret E)|].
destruct(IHp2 Check root start v t ret(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Run)as(u & last & Path & R & B).
exists u,last;split;[eapply after_seq;eassumption|auto].
Qed.
End Qby6.

Module Qnv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qmo Qcu Qn8 Qnl QaP Qho ProtectedGlobal QdT Qtz.
Import Qab Qaa Qby6 QaXe QqV Qcd QgY QbT QaCW Qav QhN Qeo.
Definition system_target_globals:=List.map strlit ["beacon_roots_address";"history_storage_address";"withdrawal_request_address";
"consolidation_request_address";"builder_deposit_address";"builder_exit_address"].
Definition target_allocation k(p:prog 64):=match p with
|Seq(Call(Some(Some(Global,g),None)) f [Const n]) _=>bool_decide(k=g)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)
|_=>false end.
Definition target_suffix k:=match initializer_target(target_allocation k)fork_code with Some(Seq _ tail)=>tail|_=>Skip end.
Lemma installed_slot_prefix key:List.In key system_target_globals ->
initializer_target(target_allocation key)fork_code=Some(Seq(allocate_global_bytes key 24)(target_suffix key)).
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity. Qed.
Definition verify_target_init k:bool:=
let tail:=target_suffix k in let site:=Seq(allocate_global_bytes k 24)tail in
forallb(excluded_entry(target_allocation k)Qcd.writer_family)(functions guestAst) &&
forallb(excluded_entry(target_allocation k)init_only)(functions guestAst) &&
forallb(entry_ok k after_fork_routine)(functions guestAst) &&
keeps_key k after_fork_routine tail && arena_check fork_floor_env tail &&
negb(bool_decide(k=strlit "heap_ptr")) && target_allocation k site.
Example verify_system_target_allocations:forallb verify_target_init system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition allocated_target {F}(k:mlstring)(s:state 64 F):=exists ptr,
FLOOKUP(globals s)k=Some(ValWord ptr) /\sourceBase<=w2n ptr /\allocated_through(w2n ptr+24)(globals s).
Theorem returned_fork_target {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->allocated_target key t.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|split;[exact Low|]].
exact(credit_check_sound _ (unrelated_heap_floor _) _ (fork_floor_sound _) _ Effects v last _ Mv Floor Tail Logic.I).
Qed.
End Qnv.

Module QaoG.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qah QT QN QG QJ Qaf Qan QbY QaV QcI Qa0 Qbq Qnv Qax QQ Qjs Qnl ProtectedGlobal Qao Qbm.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation checked_name:=(strlit "process_checked_system_transaction").
Local Abbreviation unchecked_name:=(strlit "process_unchecked_system_transaction").
Definition system_header (is_checked:bool)(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g _ tail)=>bool_decide(f=strlit "state_fresh_tx")&&bool_decide(g=strlit "ext_code_of")&&
match tail with Seq _ _=>is_checked|DecCall _ _ _ _ _=>negb is_checked|_=>false end
|_=>false end.
Definition sys_name is_checked f:=bool_decide(f=if is_checked:bool then checked_name else unchecked_name).
Lemma system_caller_checks b:
forallb(declaration_origin(system_header b)(sys_name b))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent(system_header b)(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. destruct b;vm_compute;split;reflexivity. Qed.
Definition local_forward(p:prog 64):=match p with DecCall _ _ f (Var Local k::_) _|Call _ f (Var Local k::_)=>
bool_decide(f=unchecked_name)&&bool_decide(k=target)|_=>false end.
Definition forward_site:=List.hd Skip(guest_sites local_forward QG.entry_call).
Definition forward_path:=spine_route local_forward checked.
Example system_forward_ancestry:
guest_sites local_forward QG.entry_call=[forward_site] /\
unique_route forward_path local_forward checked forward_site /\slot_route target forward_path checked=true /\
forallb(fun k=>keeps_key k after_fork_routine checked)system_target_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition permitted_argument is_checked scope k:bool:=
match scope with Global=>existsb(fun g=>bool_decide(g=k))system_target_globals
|Local=>negb is_checked&&bool_decide(k=target) end.
Definition invalid_system_call is_checked(p:prog 64):=let classify f args:=
sys_name is_checked f && negb(match args with Var scope k::_=>permitted_argument is_checked scope k|_=>false end)in
match p with Call _ f args|DecCall _ _ f args _=>classify f args|_=>false end.
Lemma classified_calls b:forallb(excluded_entry(invalid_system_call b)(fun _=>true))(functions guestAst)=true.
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma system_actual_site {F} (b:bool)(start s:state 64 F) p args:
code start=guest_table ->reached QG.entry_call start p s ->
calls_here p(if b then checked_name else unchecked_name)args ->
exists scope k rest,args=Var scope k::rest /\permitted_argument b scope k=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (classified_calls b) QG.entry_call start p s C ltac:(destruct b;reflexivity) At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[invalid_system_call]in Good;
assert(Name:sys_name b(if b then checked_name else unchecked_name)=true)by(destruct b;reflexivity);
rewrite Name in Good;cbn[andb]in Good;apply Bool.negb_false_iff in Good.
all:destruct args as[|arg rest];[discriminate Good|destruct arg;try discriminate Good;do 3 eexists;split;[reflexivity|exact Good]].
Qed.
End QaoG.

Module Qm1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qah QbH QaoG QT QN QG QJ Qaf Qan QaV QbY QcI Qbq Qa0 Qnv Qax QQ Qnl ProtectedGlobal Qao Qbm Qbp QU Qaa.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation ch:=(strlit "process_checked_system_transaction").
Local Abbreviation un:=(strlit "process_unchecked_system_transaction").
Definition system_callee(b:bool):=if b then checked else unchecked.
Lemma system_first_argument {F}(b:bool)(s:state 64 F)scope key rest ls rt ptr:
code s=guest_table ->QJ.entry_call s(if b then ch else un)(Var scope key::rest)(system_callee b)ls rt ->
has_word(set_locals ls(dec_clock s))target ptr ->eval s(Var scope key)=Some(ValWord ptr).
Proof.
intros C(vs & A & L & _) Ptr;cbn [extra.OPT_MMAP]in A.
destruct(eval s(Var scope key))as[val|]eqn:Read;[|discriminate A].
destruct(extra.OPT_MMAP(eval s)rest)as[vals|];[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C in L;destruct b.
- assert(Fn:FLOOKUP guest_table ch=Some([(target,One)],(checked,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as Loc _|discriminate L].
subst ls;change(Some val=Some(ValWord ptr)) in Ptr;exact Ptr.
- assert(Fn:FLOOKUP guest_table un=Some([(target,One);(strlit "data",One);(strlit "data_n",One)],(unchecked,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as Loc _|discriminate L];subst ls.
destruct vals as[|v1 [|v2 rem]];change(Some val=Some(ValWord ptr))in Ptr;exact Ptr.
Qed.
Lemma incoming_target_binding {F} (b:bool)(start u:state 64 F) ptr:
code start=guest_table ->reached QG.entry_call start(system_callee b)u ->has_word u target ptr ->
exists site caller scope key rest,reached QG.entry_call start site caller /\
calls_here site(if b then ch else un)(Var scope key::rest) /\permitted_argument b scope key=true /\
eval caller(Var scope key)=Some(ValWord ptr) /\globals u=globals caller.
Proof.
intros C At Ptr;destruct(system_caller_checks b)as(D & Parents).
destruct(reached_incoming (system_header b)(fun _=>false)(sys_name b) D Parents QG.entry_call start u (system_callee b)
C ltac:(destruct b;reflexivity) ltac:(destruct b;reflexivity) At ltac:(destruct b;reflexivity))
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold sys_name in Name;apply bool_decide_spec in Name;subst fn.
destruct(system_actual_site b start caller site args C Visit Here)as(scope & key & rest & -> & Good).
exists site,caller,scope,key,rest;split;[exact Visit|split;[exact Here|split;[exact Good|split;[|reflexivity]]]].
exact(system_first_argument b caller scope key rest ls rt ptr (path_code _ _ C _ _ Visit) Enter Ptr).
Qed.
Lemma permitted_system_global b k:permitted_argument b Global k=true ->List.In k system_target_globals.
Proof. intro H;apply existsb_exists in H as(g & In & Eq);apply bool_decide_spec in Eq;now subst. Qed.
Theorem system_target_origin {F}(start s:state 64 F)ptr:
code start=guest_table ->reached QG.entry_call start unchecked s ->has_word s target ptr ->
exists key,List.In key system_target_globals /\FLOOKUP(globals s)key=Some(ValWord ptr).
Proof.
intros C At Ptr;destruct(incoming_target_binding false start s ptr C At Ptr)as(site & caller & scope & key & rest & Visit & Here & Good & Arg & G).
destruct scope.
- change(bool_decide(key=target)=true)in Good;apply bool_decide_spec in Good;subst key.
assert(Mat:local_forward site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct system_forward_ancestry as(Catalog & Unique & Safe & Stable).
pose proof(reached_selected _ _ _ _ _ C Visit Mat)as Member;rewrite Catalog in Member;destruct Member as[<-|[]].
destruct(recover_route _ _ _ _ _ _ Unique C Visit)as(entry & Entry & Steps).
pose proof(lexical_slot _ _ _ _ target entry caller Unique Safe (path_code _ _ C _ _ Entry) Steps)as Slot.
change(FLOOKUP(locals caller)target=Some(ValWord ptr))in Arg;rewrite Slot in Arg.
destruct(incoming_target_binding true start entry ptr C Entry Arg)as(p & u & sc & k & args & V & Call & Allow & A & Gl).
destruct sc;[discriminate Allow|].
pose proof(permitted_system_global true k Allow)as Key;exists k;split;[exact Key|].
pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations k Key)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite G,(proj2(reached_keeps_key _ _ Closed _ _ _ _ (path_code _ _ C _ _ Entry)
((proj1(forallb_forall _ _))Stable k Key)(route_reaches _ _ _ _ _ Steps))),Gl;exact A.
- exists key;split;[exact(permitted_system_global false key Good)|rewrite G;exact Arg].
Qed.
End Qm1.

Module QeA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbc Qmo QJ Qaf QT QN Qaa QaXe Qnl Qbj6 Qax QG Qav QQ Qao Qbx Qac QaR QkZ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma split_sequence_tail {F} n p(s t:state 64 F):
evaluate(fst(split_sequence n p),s)=(None,t) ->reached p s(snd(split_sequence n p))t.
Proof.
revert p s t;induction n as[|n IH];intros p s t Run.
- change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;apply reached_root.
- destruct p;try solve[change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;apply reached_root].
cbn[split_sequence]in *;destruct(split_sequence n p2)as[a b]eqn:Parts;cbn[fst snd]in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[res|]mid]eqn:E;[discriminate Run|].
specialize(IH p2 mid t);rewrite Parts in IH;refine(reached_trans _ _ _ _ _ _ _ (IH Run)).
eapply reached_child;[apply reached_root|apply seq_right_run;exact E].
Qed.
Definition system_body_marker(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g _ _)=>bool_decide(f=strlit "state_fresh_tx")&&bool_decide(g=strlit "ext_code_of")
|_=>false end.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Example before_system_fork:forallb(excluded_entry system_body_marker fork_startup)(functions guestAst)=true /\
init_spine system_body_marker fork_startup 13 main_body=true /\
snd(split_sequence 13 main_body)=Seq fork_call post_fork /\system_body_marker sys=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem system_after_fork {F}(start s:state 64 F):
code start=guest_table ->reached QG.entry_call start sys s ->
exists u v ret last,reached QG.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached post_fork last sys s /\code last=guest_table.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct before_system_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main sys s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ From).
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed fork_call _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(fork_call,x)=(None,_) |- _=>destruct(returning_local_call x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([],(fork_code,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(f_equal (@globals 64 F) Frame)|split;[exact Rest|exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
End QeA.

Module Qm0.
Import Base Classical.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Ast.
Import Qah Qcv QeA Qnv Qnl QT QN QG QQ QJ Qax Qf2 Qju Qjh Qck Qcd QcK QbR Qan QaO Qjs ProtectedGlobal Qae QaP.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Example sys_heap_checks:
forallb(excluded_entry system_body_marker Qcd.writer_family)(functions guestAst)=true /\
excludes_site mem_init_mark after_fork_routine post_fork=true /\check_marks [] post_fork=true /\writes_other_heap post_fork=true /\
forallb(fun k=>keeps_key k after_fork_routine post_fork)system_target_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem system_static_target {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys s ->
List.In key system_target_globals ->allocated_target key s.
Proof.
intros M B At Member;destruct(system_after_fork start s (proj1 M) At)as(en & mid & ret & last & Reach & Run & Globals & Post & C).
destruct(returned_fork_target start en mid key ret Member M B Reach Run)as(ptr & Ptr & Low & Floor).
destruct sys_heap_checks as(Table & NoInit & Marks & Pure & All).
destruct output_floor_checks as(_ & Closed & _).
pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_ & _) & Stable) & _) & _) & _) & _).
exists ptr;split.
- rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ C ((proj1(forallb_forall _ _))All key Member) Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(runtime_heap_floor post_fork last (w2n ptr+24) C _ system_body_marker Table Marks Pure _ _ _ Post (proj2(proj2(proj2 before_system_fork)))).
+ intros p u args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
+ change(allocated_through(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End Qm0.

Module Qrw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme ProtectedGlobal Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QcC Qcv.
Import Qaa Qe6 QnY Qiz QiE Ql1 QtL QlD Qio QbP QnW Qah.
Import Qoh Qsu QsD QiP QaO QgY.
Import Qaf Qbf QbF.
Import Qs8 Qai Qsv QbJ.
Import Qdv QkT Qbh1 QeW Qr0 QcI QeP Qdg.
Definition observes_message_alloc p:=root_constructor_mark p || root_open_header p.
Example message_alloc_excludes_writers:forallb(excluded_entry observes_message_alloc arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example message_alloc_excludes_initializers:forallb(excluded_entry observes_message_alloc init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem paired_message_arenas {F}(s u:state 64 F) p lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from QG.entry_call s lower ->saved_pair_words QG.entry_call s lower ->
observes_message_alloc p=true ->reached QG.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
apply(paired_source_arena observes_message_alloc s u p lower message_alloc_excludes_writers message_alloc_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma paired_earlier_constructors {F}(start:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
earlier_constructors start lower.
Proof. intros M B U P p s H At Low;destruct H as[H|H];subst p;lazymatch type of At with reached _ _ ?q _=>exact(paired_message_arenas start s q lower M B U P eq_refl At Low) end. Qed.
End Qrw.

Module QajG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qh0 Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Import QaO Qn9 Qve Qm1 Qm0 Qnv Qhp Qbq Qrw Qai QbJ Qr0 Qaa Qab QbH.
Import QbcJ.
Local Lemma installed_recipient_field {F} ptr : @QbcJ.target_phase ptr 32 F false Qn9.system_field_steps Qn9.system_fields.
Proof. QbcJ.install_target_field. Qed.
Theorem system_message_recipient {F}(start last:state 64 F) msg lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_route last ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->
exists ptr,has_word last(strlit "target")ptr /\sourceBase<=w2n ptr /\allocated_region last msg /\gas_cell last msg 24=panSem.Word ptr /\gas_cell last msg 32=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M;pose proof(proj1 Map0)as C.
destruct(reached_system_first_read_target start last C Site)as(sys & mid & ex & ef & ptr & ev & mark & after & Root & Route & _ & _ & _ & Target & _).
destruct(system_target_origin start sys ptr C Root Target)as(key & Member & Actual).
destruct(system_static_target start sys key Map0 B Root Member)as(other & G & Low & Floor);rewrite Actual in G;injection G as <-.
assert(Last:has_word last(strlit "target")ptr).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (path_code _ _ C _ _ Root) Route);exact Target. }
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(route_reaches _ _ _ _ _ Steps)as Reach.
pose proof(path_clock_bound _ _ _ _ Reach)as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:has_word en(strlit "target")ptr).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map) Steps)in Last;exact Last. }
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & -> & Region) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:has_word entry(strlit "target")ptr)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:QbcJ.target_fact ptr 24 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
assert(Fact32:QbcJ.target_fact ptr 32 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(installed_recipient_field ptr entry last m Fact32 Rest)as(_ & _ & _ & _ & Rec).
destruct(QbcJ.installed_operand_fields ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exists ptr;exact(conj Last(conj Low(conj R(conj(Cell eq_refl)(Rec eq_refl))))).
Qed.
End QajG.

Module QdO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Definition code_row_at {F}(s:state 64 F)owner tab stop:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\stored_record_table s owner tab stop code_row.




Definition older_empty_block {F}(s:state 64 F)(owner tab:word 64):=exists bs block frontier,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 block /\empty_owned_table s frontier block 20 24 no_segments /\
w2n frontier<=w2n(owner+n2w 40)%w /\w2n frontier<=w2n tab.
Lemma code_row_after_empty_read {F}(s t:state 64 F)owner tab stop ret:
mapped s ->code_row_at s owner tab stop ->older_empty_block s owner tab ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->code_row_at t owner tab stop.
Proof.
intros M (Ts & (Dom & Handle) & Fit & Table) (bs & block & frontier & Bs & Slot & Empty & Lower & Before) Run.
destruct(empty_block_read_frame s t bs block frontier 20 24 ret M Bs Slot Empty Run)as(Gl & Live & Keep).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Same.
split;[rewrite Gl;exact Ts|split;[split;[rewrite Same;exact Dom|unfold gas_cell;rewrite Keep by exact Lower;exact Handle]|split;[exact Fit|]]].
apply(empty_header_transport s t stop stop tab _ _ _ Table (N.le_refl _) Same);intros off Sm;unfold gas_cell;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia].
Qed.
Import QajG Qaf Qbq QaO QbJ Qai Qcn.
End QdO.

Module QdB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam Qe8.
Import Qg7 Qjb Qja QcB Qdi Qaf Qay.


Definition older_words {F}(s t:state 64 F)(base:word 64):=forall a,88<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a.
End QdB.

Module Qcvn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qh0 Qdf.
Import QaI Qad Qbcy Qls QaU QaC Qdk Qae.
Local Opaque evaluate guest_table.
Import alignment.
Import QawQ QazO QIT.
Theorem fresh_environment_words {F}(s t:state 64 F) te ret:
code s=guest_table ->heap_ptr_at s te ->aligned 3 te ->w2n te+200<=dimword 64 ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord te /\zero_words_before t te 25.
Proof.
intros C H Align Fit E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 200) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "te")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;unfold heap_ptr_at in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hp;rewrite H in Hp;injection Hp as <-.
split;[reflexivity|].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
change(zero_words_before z te 25).
refine(zeroed_word_range 200 _ z te _ ltac:(vm_compute;reflexivity) eq_refl _ _ Align Fit Clear).
all:unfold has_word;change(locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord te) |+ (strlit "n",ValWord(n2w 200)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Corollary fresh_environment_authorizations {F}(s t:state 64 F) te ret:
code s=guest_table ->heap_ptr_at s te ->aligned 3 te ->w2n te+200<=dimword 64 ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord te /\gas_cell t te 152=panSem.Word(n2w 0).
Proof.
intros C H A Room Run;destruct(fresh_environment_words s t te ret C H A Room Run)as[Result Words].
split;[exact Result|exact(Words 19 eq_refl)].
Qed.
End Qcvn.

Module Q4s.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qh0 Qdf.
Import QaI Qad Qbcy Qls QaU QaC Qdk Qae.
Local Opaque evaluate guest_table.
Import Qeg QcI QdY Qcvn.
Definition system_environment_setup:=match find_binding(strlit "te")(function_body guestFn_process_unchecked_system_transaction)
with Some(DecCall _ _ _ _ b)=>b|_=>Skip end.
Definition environment_store_steps:=List.repeat seq_second 5.
Section Setup.
Context {F:Type}(te sender target:word 64).
Definition setup_fields (s:state 64 F):=has_word s(strlit "te")te /\ has_word s(strlit "target")target /\
FLOOKUP(globals s)(strlit "vm_system_address")=Some(ValWord sender) /\heap_ptr_at s(heap_next te(n2w 200)) /\gas_cell s te 152=panSem.Word(n2w 0).
Definition setup_phase ds p:=forall s t,setup_fields s ->follows_route ds p s system_constructor t ->setup_fields t.
Lemma setup_store_step ds p off rhs:off<=88 ->p<>Store(increment(strlit "te")(n2w off))rhs ->
w2n te+200<=dimword 64 ->
(forall s v,setup_fields s ->eval s rhs=Some v ->N.of_nat(List.length(flatten v))<=4) ->
setup_phase ds p ->setup_phase(seq_second::ds)(Seq(Store(increment(strlit "te")(n2w off))rhs)p).
Proof.
intros Small Diff Room Width More s last H (q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
destruct H as(T & K & G & Heap & Z);apply(More u last);[|exact Tail].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(store_keeps_bindings _ _ _ _ W)as[L Gl];
destruct(bounded_store_effect _ _ s u None _ 32 (increment_eval s _ te(n2w off)T)
ltac:(rewrite frame_slot_offset by lia;lia) ltac:(intros v V;pose proof(Width s v (conj T(conj K(conj G(conj Heap Z)))) V);lia) W)as(_ & Keep) end.
unfold setup_fields,has_word,gas_cell,heap_ptr_at in *;rewrite L,Gl,Keep;[auto|right;rewrite !frame_slot_offset by lia;lia].
Qed.
Lemma quad_setup_width (s:state 64 F)a v:eval s(panLang.Load(Comb[One;One;One;One])a)=Some v ->
N.of_nat(List.length(flatten v))<=4.
Proof.
cbn[eval];destruct(eval s a)as[[[w]| |]|];intro E;try discriminate E.
destruct(is_wf_shape _ _)eqn:Q in E;try discriminate E.
pose proof((proj1 mem_loads_some_shape_eq) _ _ _ _ _ _ E)as Sh.
assert(Len:forall(xs:list(panSem.word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)
by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,length_flatten_eq_size_of_shape;rewrite Sh;reflexivity.
Qed.
Lemma initialized_setup_fields:w2n te+200<=dimword 64 ->setup_phase environment_store_steps system_environment_setup.
Proof.
intro Room;unfold system_environment_setup,environment_store_steps;cbn[List.repeat].
repeat first [apply setup_store_step;[lia|discriminate|exact Room| |]|
solve[intros s v (T & K & G & Z) E;first[change(FLOOKUP(globals s)(strlit "vm_system_address")=Some v)in E;rewrite G in E;injection E as <-;change(1<=4);lia
|change(FLOOKUP(locals s)(strlit "target")=Some v)in E;unfold has_word in K;rewrite K in E;injection E as <-;change(1<=4);lia
|eapply quad_setup_width;exact E|injection E as <-;change(1<=4);lia]]].
intros s t H (_ & <-);exact H.
Qed.
End Setup.
End Q4s.

Module Qahy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qh0 Qdf.
Import QaI Qad Qbcy Qls QaU QaC Qdk Qae.
Local Opaque evaluate guest_table.
Import Qeg QcI QdY Qcvn.
Import alignment.
Import SourceSemantics.
Import Q4s QIT Qzr QcC Qc2 QbS Qav Qak Qab Qbq Qhp.
Definition system_environment_bind:=DecCall(strlit "te") One(strlit "te_new")[]system_environment_setup.
Definition environment_to_message:=binding_tail::environment_store_steps.
Definition system_message_binding:=path_mark system_to_message system_route_mark.
Example environment_message_route:unique_route environment_to_message system_message_binding system_environment_bind system_constructor.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma environment_allocation_fits {F}(s t:state 64 F)te ret:
code s=guest_table ->heap_ptr_at s te ->w2n te<=scratchStart ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
w2n te+200<=w2n(heap_next te(n2w 200))<=scratchStart.
Proof.
intros C Hp Hi Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 200) val C eq_refl B) as(p & Old & Space & Lim & _) end.
change(heap_ptr_at s p)in Old;unfold heap_ptr_at in Old,Hp;rewrite Hp in Old;injection Old as <-.
exact(conj(Space Hi)Lim).
Qed.
Local Opaque guestAst.
Theorem constructed_system_environment input ctxt s0 k last target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start system_constructor last ->
has_word last(strlit "target")target ->
exists te,has_word last(strlit "te")te /\sourceBase<=w2n te /\w2n te+200<=scratchStart /\aligned 3 te /\
gas_cell last te 152=panSem.Word(n2w 0) /\heap_ptr_at last(heap_next te(n2w 200)) /\w2n te+200<=w2n(heap_next te(n2w 200)).
Proof.
intros D start At Last.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(recover_route _ _ _ _ _ _ environment_message_route (proj1 M) At)as(s & Site & Path).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Target:has_word s(strlit "target")target).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ environment_message_route ltac:(vm_compute;reflexivity) (proj1 Me) Path)in Last;exact Last. }
destruct(transaction_environment_heap start s system_environment_bind M Base eq_refl Site)as(te & Hp & Lo & Hi & Al).
destruct Path as(q & b & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ s b environment_message_route (proj1 Me) Edge)as(pc & ls & rt & ret & z & (vs & Args & Lookup & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn Lookup)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>destruct(new_transaction_environment st z ret (proj1 Me) Run)as(p & Old & Eq & Next & Space);
change(heap_ptr_at s p)in Old;unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-;
pose proof(environment_allocation_fits st z te ret (proj1 Me) Hp Hi Run)as Bounds;
destruct(fresh_environment_authorizations st z te ret (proj1 Me) Hp Al ltac:(change(dimword 64)with 18446744073709551616;change(w2n te<=2952790016)in Hi;lia) Run)as[-> Zero] end.
lazymatch type of Tail with follows_route _ _ ?entry _ _=>set(b:=entry)in * end.
assert(Rb:reached QG.entry_call start system_environment_setup b)by(eapply reached_child;[exact Site|exact Edge]).
assert(Sender:global_word b(strlit "vm_system_address")).
{ apply(reached_global_word _ _ _ _ _ Rb);change(global_word s0(strlit "vm_system_address")).
eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
destruct Sender as(sender & Sender).
assert(Fields:setup_fields te sender target b).
{ split;[unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Target.
- exact(conj Sender(conj Next Zero)). }
destruct(initialized_setup_fields te sender target ltac:(change(dimword 64)with 18446744073709551616;change(w2n te<=2952790016)in Hi;lia) b last Fields Tail)as(AtTe & _ & _ & HpLast & Value).
exists te;split;[exact AtTe|split;[exact Lo|split;[lia|auto 6]]].
Qed.
End Qahy.

Module Qfb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qah QbH QaoG QT QN QG QJ Qaf Qan QaV QbY QcI Qbq Qa0 Qnv Qax QQ Qnl ProtectedGlobal Qao Qbm Qbp QU Qaa.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation ch:=(strlit "process_checked_system_transaction").
Local Abbreviation un:=(strlit "process_unchecked_system_transaction").
Import Qm1.
Theorem reached_system_arguments {F}(start s:state 64 F):
code start=guest_table ->reached QG.entry_call start unchecked s ->
exists t d n,has_word s target t /\has_word s(strlit "data")d /\has_word s(strlit "data_n")n.
Proof.
intros C At;destruct(system_caller_checks false)as(D & Parents).
destruct(reached_incoming (system_header false)(fun _=>false)(sys_name false) D Parents QG.entry_call start s (system_callee false)
C eq_refl eq_refl At eq_refl)as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold sys_name in Name;apply bool_decide_spec in Name;subst fn.
destruct Enter as(vs & _ & Lookup & _);unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Visit)in Lookup.
assert(Fn:FLOOKUP guest_table un=Some([(target,One);(strlit "data",One);(strlit "data_n",One)],(unchecked,One)))by(vm_compute;reflexivity).
rewrite Fn in Lookup;change (system_callee false) with unchecked in Lookup.
destruct(_ && _)%bool eqn:Shapes in Lookup;[|discriminate Lookup].
pose proof(f_equal (fun x=>match x with Some (_, (l,_))=>l|None=>ls end) Lookup)as Loc;cbn iota beta in Loc;subst ls.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh as[|a x b xs X Rest];subst;inversion Rest as[|a y b ys Y Tail];subst;inversion Tail as[|a z b zs Z Nil];subst;inversion Nil;subst.
destruct(shaped_one _ (eq_sym X))as[t ->];destruct(shaped_one _ (eq_sym Y))as[d ->];destruct(shaped_one _ (eq_sym Z))as[n ->].
exists t,d,n;repeat split;reflexivity.
Qed.

Import Qhp Qahy Q4s QdY.
Definition before_message:=seq_second::binding_tail::environment_to_message.
Example argument_path:unique_route before_message system_message_binding unchecked system_constructor.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_constructor_inputs {F}(start s:state 64 F):
code start=guest_table ->reached QG.entry_call start system_constructor s ->
exists t d n c len,has_word s target t /\has_word s(strlit "data")d /\has_word s(strlit "data_n")n /\
FLOOKUP(locals s)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord len]).
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ argument_path C At)as(sys & Site & Route).
destruct(reached_system_arguments _ _ C Site)as(t & d & n & T & D & N).
pose proof(path_code _ _ C _ _ Site)as Cs.
assert(Keep:forall key,List.In key [target;strlit "data";strlit "data_n"] ->
FLOOKUP(locals s)key=FLOOKUP(locals sys)key).
{ intros key [<-|[<-|[<-|[]]]];eapply (lexical_slot _ _ _ _ _ _ _ argument_path);first[exact Cs|exact Route|vm_compute;reflexivity]. }
destruct Route as(q & mid & [= <-] & First & q2 & after & [= <-] & Binding & Rest).
assert(Cm:code mid=guest_table)by(eapply child_code;[exact Cs|exact First]).
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local target]system_ext_tail)
mid system_ext_tail after)in Binding.
assert(Ca:code after=guest_table)by(eapply child_code;[exact Cm|exact Binding]).
pose proof(lexical_slot _ _ _ _ (strlit "code") _ _ environment_message_route ltac:(vm_compute;reflexivity) Ca Rest)as KeptCode.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cm Fn L)as Bad;discriminate Bad end.
- match goal with H:shape_of ?v=Comb[One;One] |- _=>destruct(shaped_pair v H)as(c & len & ->)end.
exists t,d,n,c,len;unfold has_word;rewrite (Keep target),(Keep(strlit "data")),(Keep(strlit "data_n")),KeptCode;
try solve[cbn[List.In];tauto];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qfb.

Module QwY.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qb9 Qln QmP QkQ Qj4.
Import Qrf Qbx QjE Qqv Qjb.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdn Qah Qun QiM.
Import Qpv Qb8 QwL Qg4 QbW.
Import Qa3 Qoi QY.
Definition block_tail_writes (base a:word 64):=a<>(base+n2w 56)%w /\a<>(base+n2w 64)%w /\a<>(base+n2w 72)%w.
Lemma block_clear_effect {F}(s t:state 64 F) base off:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->evaluate(set_zero_field off,s)=(None,t) ->
globals t=globals s /\forall a,a<>(base+n2w off)%w ->memory t a=memory s a.
Proof.
intros G Run;destruct(store_keeps_bindings _ _ _ _ Run) as(_ & Gl);split;[exact Gl|].
assert(Addr:eval s(global_field(strlit "bs")(n2w off))=Some(ValWord(base+n2w off)%w)).
{ unfold global_field;cbn [eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(stored_scalar s t _ (panLang.Const(n2w 0)) _ (Word(n2w 0)) Addr eq_refl Run))).
Qed.
Theorem block_extra_result {F}(s t:state 64 F) base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->heap_ptr_at s hp ->
aligned 3 hp ->sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(block_extra,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
records_in_order t base hp stop [account_index_table] /\
forall a,w2n a+8<=w2n hp ->block_tail_writes base a ->memory t a=memory s a.
Proof.
intros M G Hp Al Low Room Limit Run;destruct(return_after_store _ _ _ _ _ _ Run) as(u & W1 & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(v & W2 & Last).
destruct(block_clear_effect s u base 56 G W1) as(G1 & F1).
destruct(block_clear_effect u v base 64 ltac:(rewrite G1;exact G) W2) as(G2 & F2).
assert(C:@record_tail_contract F(strlit "bs")80 [account_index_table](record_chain(strlit "bs")account_index_table journal_tail)).
{ apply record_chain_sound;[now right|vm_compute;reflexivity|intros r [<-|[]];vm_compute;discriminate|intros r []|apply journal_tail_checked]. }
destruct(C v t base hp ret (mapped_preserved _ _ _ _ W2 (mapped_preserved _ _ _ _ W1 M)) ltac:(rewrite G2,G1;exact G)
ltac:(unfold heap_ptr_at;rewrite G2,G1;exact Hp) Al Low Room Limit Last) as(stop & H & A & End & Result & Frame).
exists stop;split;[exact H|split;[exact A|split;[exact End|split;[exact Result|]]]].
intros a Bound (D1 & D2 & D3);rewrite(Frame a Bound),F2,F1;try assumption;[reflexivity|].
intros r [<-|[]];exact D3.
Qed.
End QwY.

Module QwZ.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qb9 Qln QmP QkQ Qj4.
Import Qrf Qbx QjE Qqv Qjb Qoi.
Import Qbw QY QaD.

Import QaA Qaj Qah Qun QiM.
Import Qpv.
Import Qb8.
Import QaJ Qdn.
Lemma records_order_frame {F}(s t:state 64 F) base lo hi rows width (untouched:word 64->Prop):
records_in_order s base lo hi rows ->w2n base+width<=w2n lo ->
memaddrs t=memaddrs s ->
(forall r,List.In r rows ->record_offset r+8<=width /\untouched(base+n2w(record_offset r))%w) ->
(forall a,w2n base+width<=w2n a ->untouched a) ->
(forall a,w2n a+8<=w2n hi ->untouched a ->memory t a=memory s a) ->
records_in_order t base lo hi rows.
Proof.
intros Table;revert lo Table;induction rows as[|r rs IH];intros lo Table Begin Dom Fields High Frame;[exact Table|].
destruct Table as(tab & stop & L & (Slot & Bound & Empty) & R & Tail).
destruct(Fields r(or_introl eq_refl)) as(Offset & Safe).
pose proof(w2n_lt hi) as Lim.
exists tab,stop;split;[exact L|split;[|split;[exact R|apply(IH stop Tail ltac:(lia) Dom);[intros r' I;apply Fields;now right|exact High|exact Frame]]]].
split;[destruct Slot as(D & Read);split;[rewrite Dom;exact D|unfold gas_cell;rewrite Frame;[exact Read|rewrite frame_slot_offset by lia;lia|exact Safe]]|split;[exact Bound|]].
apply(empty_header_transport s t stop stop tab _ _ _ Empty ltac:(lia) Dom).
intros k K;unfold gas_cell;apply Frame;[rewrite frame_slot_offset by lia;lia|apply High;rewrite frame_slot_offset by lia;lia].
Qed.


Lemma record_lists_append {F}(s:state 64 F) base lo mid hi rows more:
w2n mid<=w2n hi ->records_in_order s base lo mid rows ->records_in_order s base mid hi more ->
records_in_order s base lo hi (rows++more).
Proof.
intros Grow;revert lo;induction rows as[|r rs IH];intros lo H T.
- change(w2n lo<=w2n mid) in H;cbn [app];destruct more as[|x xs];[cbn [records_in_order] in *;lia|].
destruct T as(tab & stop & A & Table & B & Tail);exists tab,stop;split;[lia|auto].
- destruct H as(tab & stop & L & Table & E & Tail);exists tab,stop;split;[exact L|split;[exact Table|split;[lia|exact(IH stop Tail T)]]].
Qed.
End QwZ.

Module Qw4.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qb9 Qln QmP QkQ Qj4.
Import Qrf Qbx QjE Qqv Qjb.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdn Qah Qun QiM.
Import Qpv Qb8 QwL Qg4 QbW.
Import Qa3 Qoi QY.
Import QwY QwZ.
Theorem block_record_tables {F}(s t:state 64 F) base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->heap_ptr_at s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(block_state_fields,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\exists stop,heap_ptr_at t stop /\aligned 3 stop /\
w2n hp<=w2n stop<=w2n heap_limit /\records_in_order t base hp stop (block_rows++[account_index_table]).
Proof.
intros M G P Al Low B Limit Run.
split;[rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (block_state_fields,s) (proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact G|].
rewrite block_initializer_shape in Run;destruct(return_after_store _ _ _ _ _ _ Run) as(u & Store & Tail).
destruct(store_keeps_bindings _ _ _ _ Store) as(_ & Gu).
destruct(record_sequence_prefix (strlit "bs")80 block_rows block_extra u t base hp ret (or_intror eq_refl) block_rows_checked
(mapped_preserved _ _ _ _ Store M) ltac:(rewrite Gu;exact G) ltac:(unfold heap_ptr_at;rewrite Gu;exact P) Al Low B Limit Tail)
as(mid & after & (Ptr & A & Grow & Prefix & _) & Map & _ & Bind & Extra).
destruct(block_extra_result mid t base after ret Map Bind Ptr A ltac:(lia) ltac:(lia) ltac:(lia) Extra)
as(stop & Final & Aligned & End & Last & Same).
exists stop;split;[exact Final|split;[exact Aligned|split;[lia|]]].
apply(record_lists_append t base hp after stop block_rows [account_index_table] ltac:(lia));[|exact Last].
apply(records_order_frame mid t base hp after block_rows 80 (block_tail_writes base) Prefix B (proj1(evaluate_invariants _ _ _ _ Extra))).
- intros r In;pose proof(planned_offsets 80 block_rows block_rows_checked r In) as Width;split;[exact Width|].
assert(L:w2n base+80<dimword 64) by(pose proof(w2n_lt hp);lia).
assert(Small:record_offset r<=48) by(cbv [block_rows List.In] in In;repeat destruct In as[<-|In];try contradiction;vm_compute;discriminate).
unfold block_tail_writes;repeat split;intro E;apply(f_equal w2n) in E;rewrite !frame_slot_offset in E by lia;lia.
- intros a H;unfold block_tail_writes;repeat split;intro E;subst a;rewrite frame_slot_offset in H by(pose proof(w2n_lt hp);lia);lia.
- exact Same.
Qed.
End Qw4.

Module QdH.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qb9 Qln QmP QkQ Qj4.
Import Qrf Qbx QjE Qqv Qjb.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdn Qah Qun QiM.
Import Qpv Qb8 QwL Qg4.
Import Qa3 Qoi QY.
Import QwY QwZ.
Import Qab Qw4 Qbu Qb6 QwF Qeo QaL QbT Qay QbW.
Definition block_allocation_mark(p:prog 64):=match p with
|Seq (panLang.Call(Some(Some(Global,k),None)) f _) _=>bool_decide(k=strlit "bs" /\ f=strlit "alloc")
|_=>false end.
Definition block_creation:=Seq(allocate_global_bytes(strlit "bs")80)block_state_fields.
Example block_factory_position:prefix_target block_allocation_mark [] (function_body guestFn_state_init)=Some block_creation.
Proof. reflexivity. Qed.
Theorem state_init_record_tables {F}(s t:state 64 F) ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base stop,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\sourceBase<=w2n base /\
heap_ptr_at t stop /\aligned 3 stop /\w2n base+80<=w2n stop<=w2n heap_limit /\
records_in_order t base (heap_next base(n2w 80)) stop (block_rows++[account_index_table]).
Proof.
intros M Arenas Run;set(root:=function_body guestFn_state_init) in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)
as(u & last & Path & At & _ & Whole).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
pose proof(arena_check_sound _ block_setup_env_sound (before_mark block_allocation_mark root)
ltac:(vm_compute;reflexivity) s pre _ M Arenas Cut Logic.I) as (base & fp & sp & Ptr & Ord).
pose proof(f_equal snd Data) as G;change(globals pre=globals u) in G;unfold arena_pointers in Ptr;rewrite G in Ptr.
destruct Ord as(Low & Limit & _);pose proof(path_mapped _ _ _ _ M At) as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)
as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 base (proj1 Mu)(proj1 Ptr) Limit eq_refl Alloc) as(Room & High & Al & Gl).
set(h:=heap_next base(n2w 80)) in *.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base)) by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:heap_ptr_at mid h) by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(block_record_tables mid last base h ret (mapped_preserved _ _ _ _ Alloc Mu) B H Al ltac:(lia) Room High Init)
as(Binding & stop & Post & A & End & Tables).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole) as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z)) in All;rewrite Run in All;injection All as <-.
pose proof(f_equal fst Keep) as Mem;change(memory t=memory last) in Mem.
pose proof(f_equal snd Keep) as G2;change(globals t=globals last) in G2.
pose proof(mapped_preserved _ _ _ _ Run M) as Mt;pose proof(mapped_preserved _ _ _ _ Whole Mu) as Ml.
assert(Dom:memaddrs t=memaddrs last) by(rewrite(proj2 Mt),(proj2 Ml);reflexivity).
exists base,stop;split;[rewrite G2;exact Binding|split;[exact Low|split;[unfold heap_ptr_at;rewrite G2;exact Post|split;[exact A|split;[lia|]]]]].
apply(records_order_frame last t base h stop _ 80 (fun _=>True) Tables Room Dom).
- intros r Inside;split;[|exact Logic.I];apply in_app_or in Inside as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- intros;exact Logic.I.
- intros a _ _;rewrite Mem;reflexivity.
Qed.
End QdH.

Module Qww.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QaO QcC Qcv.
Import Qe6 QgY Qot Qbi.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC.
Import Parameters.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa Qad Qae QrF QGH QhO Qf2 QuY Qn8.
Import alignment.
Import QmT Qap Qij QcG.
Import QAK Qao QaP QbT Qju Qck.
Import QgR QdH.
Example block_record_floor_checks:
forallb(excluded_entry block_allocation_mark early_calls)(functions guestAst)=true /\
forallb(excluded_entry block_allocation_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_block_record {F} a b (s dest:state 64 F) p:
code s=guest_table ->block_allocation_mark(Seq a b)=false ->excludes_site block_allocation_mark early_calls a=true ->block_allocation_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 block_record_floor_checks) _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem block_record_permanent_floor {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
block_allocation_mark p=true ->reached QG.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_block_record first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_block_record sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_block_record sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ block_allocation_mark (proj2 block_record_floor_checks) Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qww.

Module QajX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qh0 Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import Qn9.
Section Environment.
Variable ptr slot:word 64.
Variable contents:panSem.word_lab 64.
Definition environment_fact {F}(paid:bool)(s:state 64 F) msg:=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\ has_word s(strlit "te")ptr /\
(paid=true ->gas_cell s msg 8=panSem.Word ptr) /\w2n slot<w2n msg /\memory s slot=contents.
Definition environment_phase {F} paid ds p:=forall(s last:state 64 F) msg,environment_fact paid s msg ->
follows_route ds p s system_route last ->environment_fact true last msg.
Definition environment_effect {F} paid next p:=forall(s t:state 64 F) msg,environment_fact paid s msg ->evaluate(p,s)=(None,t) ->environment_fact next t msg.
Lemma environment_sequence {F} paid next a b ds:a<>b ->@environment_effect F paid next a ->
@environment_phase F next ds b ->@environment_phase F paid (seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact (q & u & [= <-] & Edge & Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma environment_written {F} paid next s t msg off rhs:
off<176 ->environment_fact paid (s:state 64 F) msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->gas_cell t msg 8=panSem.Word ptr) ->environment_fact next t msg.
Proof.
intros Off (Map & M & Region & Environment & _ & Small & Old) W Keep;destruct(store_keeps_bindings _ _ _ _ W) as(L & G).
split;[eapply mapped_preserved;eassumption|split;[unfold has_word;rewrite L;exact M|split;[exact(region_globals s t msg G Region)|split;[unfold has_word;rewrite L;exact Environment|split;[exact Keep|split;[exact Small|]]]]]].
destruct Region as(hp & fp & sp & P & Ord & Top);rewrite <-Old;apply(store_above s t _ _ (msg+n2w off)%w(w2n msg) Map (increment_eval s _ msg(n2w off)M) ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia) W slot Small).
Qed.
Lemma before_environment_store {F} off rhs:off<176 ->@environment_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros Off s t msg H W;eapply environment_written;[exact Off|exact H|exact W|discriminate]. Qed.
Lemma environment_write {F}:@environment_effect F false true(Store(increment(strlit "m")(n2w 8))(Var Local(strlit "te"))).
Proof.
intros s t msg H W;eapply environment_written with(off:=8);[lia|exact H|exact W|intro _H].
exact(proj1(proj2(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ (proj1(proj2 H))) (proj1(proj2(proj2(proj2 H))) : eval s(Var Local(strlit "te"))=Some(ValWord ptr)) W))).
Qed.
Lemma later_environment_store {F} off e:8<off<176 ->@environment_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply environment_written with(off:=off);[lia|exact H|exact W|intro _H].
destruct H as(Map & M & (hp & fp & sp & Ptr & Ord & End) & _ & Gas & _).
specialize(Gas eq_refl);unfold gas_cell in Gas|-*;rewrite <-Gas.
assert(Fit:w2n msg+176<=dimword 64) by(pose proof(w2n_lt hp);lia).
apply(store_above s t _ _ (msg+n2w off)%w (w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) W).
rewrite frame_slot_offset by lia;lia.
Qed.
Lemma environment_skip {F}:@environment_effect F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as <-;exact H. Qed.
Lemma environment_end {F}:@environment_phase F true [] system_route.
Proof. intros s last msg H (_ & <-);exact H. Qed.
Lemma environment_table {F} key args b ds:key<>strlit "m" ->key<>strlit "te" ->b<>function_body guestFn_htab_new ->
@environment_phase F true ds b ->@environment_phase F true (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Nt Dist More s last msg (Map & M & (hp & fp & sp & Ptr & Ord & End) & Environment & Paid & Small & Old) (q & u & [= <-] & Edge & Steps).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);
pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w 8)%w L Map B)) as Frame;
pose proof(proj1(new_table_effect _ _ _ _ _ _ _ slot L Map B))as SlotFrame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
destruct(SlotFrame _ _ _ Ptr Ord ltac:(lia))as(_ & _ & _ & _ & Kept).
eapply More;[|exact Steps];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Environment]|].
split;[|split;[exact Small|cbn[set_var set_locals memory];rewrite Kept;exact Old]].
intro _H;unfold gas_cell;cbn [set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.

Lemma installed_environment_fields {F}:@environment_phase F false system_field_steps system_fields.
Proof.
repeat first [exact environment_end|
eapply environment_sequence;[discriminate|first[apply environment_write|apply before_environment_store;reflexivity|apply later_environment_store;split;reflexivity|apply environment_skip]|]|
apply environment_table;[discriminate|discriminate|discriminate|]].
Qed.
End Environment.
End QajX.

Module Qcvo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qh0 Qdf.
Import QaI Qad Qbcy Qls QaU QaC Qdk Qae.
Local Opaque evaluate guest_table.
Import alignment.
Import Qbf7 QawQ QazO.
Theorem fresh_message_words {F}(s t:state 64 F) m ret:
code s=guest_table ->heap_ptr_at s m ->aligned 3 m ->w2n m+176<=dimword 64 ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\zero_words_before t m 22.
Proof.
intros C Hp Al Room E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 176) val C eq_refl B) as(base & At & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "m")base) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last.
unfold heap_ptr_at in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as <-.
split;[reflexivity|].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
exact(branch_clear_words entry z m p ls2 rt2 val Ce L2 Al Room Clear).
Qed.
End Qcvo.

Module QcMG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qh0 Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import Qn9.
Import Qeg.
Definition system_scalar_rhs:list(exp 64):=[
Var Global(strlit "be");Var Local(strlit "te");Var Global(strlit "vm_system_address");
Var Local(strlit "target");Var Local(strlit "data");Var Local(strlit "data_n");
RField 0 (Var Local(strlit "code"));RField 1 (Var Local(strlit "code"));
Const(n2w 30000000);Panop Mul [Const(n2w 97920);Const(n2w 16)]].
Section Flag.
Context {F:Type}(entry:state 64 F)(msg:word 64).
Definition scalar_inputs:=forall (s:state 64 F),locals s=locals entry ->globals s=globals entry ->
forall e,List.In e system_scalar_rhs ->forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=1.
Definition flag_fact (early:bool)(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\
gas_cell s msg 136=gas_cell entry msg 136 /\(early=true ->locals s=locals entry /\globals s=globals entry).
Definition flag_phase early ds p:=forall s last,flag_fact early s ->follows_route ds p s system_route last ->gas_cell last msg 136=gas_cell entry msg 136.
Lemma flag_store early off e ds b:
(early=true /\ off+8<=136 /\List.In e system_scalar_rhs \/136<off<176) ->
Store(increment(strlit "m")(n2w off))e<>b ->scalar_inputs ->
flag_phase early ds b ->flag_phase early (seq_second::ds)(Seq(Store(increment(strlit "m")(n2w off))e)b).
Proof.
intros Bound Dist Width More s last (Map & M & Region & Old & Eq) (q & u & [= <-] & Edge & Tail).
inversion Edge;subst;[congruence|].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(store_keeps_bindings _ _ _ _ W)as(L & G);rename W into Run end.
apply(More u last);[|exact Tail];split;[eapply mapped_preserved;eassumption|split;[unfold has_word;now rewrite L|split;[eapply region_globals;eassumption|split]]].
- destruct Region as(hp & fp & sp & Ptr & Ord & End);pose proof(w2n_lt hp)as Top;rewrite <-Old;unfold gas_cell.
destruct Bound as[(-> & Small & Member)|Large].
+ destruct(Eq eq_refl)as(Le & Ge).
destruct(bounded_store_effect _ _ s u None _ 8 (increment_eval s _ msg(n2w off) M)
ltac:(rewrite frame_slot_offset by lia;lia) ltac:(intros v E;pose proof(Width s Le Ge e Member v E);lia) Run)as(_ & Keep).
apply Keep;right;rewrite !frame_slot_offset by lia;lia.
+ apply(store_above s u _ _ (msg+n2w off)%w(w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) Run);rewrite frame_slot_offset by lia;lia.
- intro Paid;rewrite L,G;exact(Eq Paid).
Qed.
Lemma flag_table early key args b ds:key<>strlit "m" ->b<>function_body guestFn_htab_new ->
flag_phase false ds b ->flag_phase early (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last (Map & M & (hp & fp & sp & Ptr & Ord & End) & Old & Eq) (q & u & [= <-] & Edge & Tail).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w 136)%w L Map B)) as Frame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
eapply More;[|exact Tail];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|split;[unfold gas_cell;cbn[set_var set_locals memory];rewrite Clean;exact Old|discriminate]].
Qed.
Lemma flag_skip early ds b:Skip<>b ->flag_phase early ds b ->flag_phase early (seq_second::ds)(Seq Skip b).
Proof.
intros Dist More s last H (q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end;eapply More;eassumption.
Qed.
Theorem constructed_flag_footprint:scalar_inputs ->flag_phase true system_field_steps system_fields.
Proof.
intro Width;repeat first [apply flag_store;[first[right;split;reflexivity|left;split;[reflexivity|split;[apply N.leb_le;reflexivity|cbn[system_scalar_rhs List.In];tauto]]]|discriminate|exact Width|]|
apply flag_table;[discriminate|discriminate|]|apply flag_skip;[discriminate|]].
intros s last (_ & _ & _ & Old & _) (_ & <-);exact Old.
Qed.
End Flag.

Theorem system_flag_after_fields {F}(entry last:state 64 F) msg te target data len be sender c n:
mapped entry ->has_word entry(strlit "m")msg ->allocated_region entry msg ->
has_word entry(strlit "te")te ->has_word entry(strlit "target")target ->
has_word entry(strlit "data")data ->has_word entry(strlit "data_n")len ->
FLOOKUP(globals entry)(strlit "be")=Some(ValWord be) ->
FLOOKUP(globals entry)(strlit "vm_system_address")=Some(ValWord sender) ->
FLOOKUP(locals entry)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord n]) ->
follows_route system_field_steps system_fields entry system_route last ->
gas_cell last msg 136=gas_cell entry msg 136.
Proof.
intros Map M Region T Target Data Len Be Sender Code Route.
refine(constructed_flag_footprint entry msg _ entry last _ _);[|split;[exact Map|split;[exact M|split;[exact Region|split;[reflexivity|auto]]]]|exact Route].
intros s L G e Member v V;unfold has_word in *;cbn[system_scalar_rhs List.In]in Member.
repeat destruct Member as[<-|Member];try contradiction;
cbn[eval extra.OPT_MMAP]in V;rewrite ?L,?G,?T,?Target,?Data,?Len,?Be,?Sender,?Code in V;
injection V as <-;reflexivity.
Qed.
End QcMG.

Module Qcvp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qh0 Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import QaO Qn9 Qve Qm1 Qm0 Qnv Qhp Qbq Qrw Qai QbJ Qr0 Qaa Qab QbH.
Import Qad Qahy QajX QsL QbS Qav Qak.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qcvo.
Lemma fresh_flag_region {F}(s t:state 64 F) ret:code s=guest_table ->guest_arenas s ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\allocated_region t m /\gas_cell t m 136=panSem.Word(n2w 0).
Proof.
intros C Arena Run;destruct(constructed_region s t ret C Arena Run)as(m & -> & R).
destruct(new_message_heap_prefix s t _ C Run)as(p & Hp & V & _);injection V as <-.
destruct Arena as(hp & fp & sp & (H & _) & Ord);unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
assert(Fit:w2n hp+176<=dimword 64)by(destruct R as(h & f & a & _ & _ & Bound);pose proof(w2n_lt h);lia).
destruct(fresh_message_words s t hp _ C H ltac:(unfold ordered_arenas in Ord;tauto) Fit Run)as(_ & Zero).
exists hp;split;[reflexivity|split;[exact R|exact(Zero 17 eq_refl)]].
Qed.
End Qcvp.

Module QX6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qh0 Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import QaO Qn9 Qve Qm1 Qm0 Qnv Qhp Qbq Qrw Qai QbJ Qr0 Qaa Qab QbH.
Import Qad Qahy QajX QsL QbS Qav Qak.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qcvo QcMG Qfb Qcvp.
Local Abbreviation fields:=Qn9.system_fields.
Local Abbreviation steps:=Qn9.system_field_steps.
Example message_flag_route:unique_route steps system_route_mark fields system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem reached_system_transfer_flag input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start system_route last ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->gas_cell last msg 136=panSem.Word(n2w 0).
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Steps))as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
destruct(reached_constructor_inputs _ _ C At)as(ptr & d & n & c & len & T & Data & Len & Code).
destruct(constructed_system_environment input ctxt s0 k en ptr D At T)as(te & Te & _).
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Ru:reached QG.entry_call start fields u)by(eapply reached_child;[exact At|exact New]).
assert(Glob:forall key,global_word s0 key ->global_word u key).
{ intros key H;apply(reached_global_word _ _ _ _ _ Ru);exact H. }
assert(Be:global_word u(strlit "be"))by(apply Glob;eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
assert(Send:global_word u(strlit "vm_system_address"))by(apply Glob;eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
destruct Be as(be & Be);destruct Send as(sender & Send).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map)as Mu;destruct(fresh_flag_region st _ _ (proj1 Map) Arena B)as(m & -> & Region & Zero) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in * end.
assert(W:has_word entry(strlit "m")m)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold has_word in M;rewrite(lexical_slot _ _ _ _ (strlit "m") entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu) Rest)in M.
unfold has_word in W;rewrite W in M;injection M as <-.
rewrite(system_flag_after_fields entry last m te ptr d n be sender c len Mu W Region);try exact Rest;try exact Be;try exact Send;try exact Zero;
unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End QX6.

Module QhW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaU QfP Qci QgX Qa8 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkr Qio.
Import Qgg QTh QnO QaM.
Import QTp Qao Qag Qce.
Import Qbi QuQ Qeo Qaa QaL QQ QaR QJ Qeu.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QwP QbM Qcu.
Import QEB QaZ Qnk.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Import QIX QahR Qahx Qae.
Import QadF QaG Qf3 QG QGH QbS Qak Qga QfH.
Import SourceSemantics Parameters.
Import alignment.
Import Qcz Qac Qaf Qad Qot Qav QaG.
Import ffi.





Definition returned_packet {F}(t:state 64 F) out :=
exists sp fp,holds(saved_arena_packet out sp fp)(memory t) /\
(sp=n2w 0 \/ (w2n sp<=scratchEnd /\ aligned 3 sp /\safe_frame_mark sp fp)).
Definition returned_frame_marks {F}(mid:state 64 F) frame :=
w2n heap_limit<=w2n frame /\w2n frame+280<=dimword 64 /\
exists sp fp,gas_cell mid frame 208=panSem.Word sp /\gas_cell mid frame 224=panSem.Word fp /\
w2n sp<=scratchEnd /\aligned 3 sp /\safe_frame_mark sp fp.
Lemma inner_exit_after_outer {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro R;induction R;[reflexivity|eapply N.le_trans;[exact IHR|eapply child_exit_clock;eassumption]]. Qed.
End QhW.

Module Q8h.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaj Qaf QU.
Import QgN QaV QeW Qbp Qcy QaL Qag.
Import Qbm.
Import Qa0 QaM.
Import Qbq Qcz Qfi.
Fixpoint route_keeps_local key ds (p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_first::rest,Seq a _=>framed key a &&route_keeps_local key rest a
|seq_second::rest,Seq a b=>framed key a &&route_keeps_local key rest b
|conditional_yes::rest,If _ a _=>route_keeps_local key rest a
|conditional_no::rest,If _ _ b=>route_keeps_local key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&route_keeps_local key rest b
|_,_=>false end.
Theorem routed_local {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
route_keeps_local key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;try apply andb_true_iff in Frame as(Safe & Next).
all:rewrite(IH _ _ Tail ltac:(eassumption) Cu Steps).
1,2:inversion Edge;subst;[reflexivity|];eapply(framed_sound _ _ Safe);[eassumption|exact Logic.I].
1,2:inversion Edge;subst;reflexivity.
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.
Example msg_routes_keep_pointer:route_keeps_local(strlit "msg")to_ordinary route_body=true /\
route_keeps_local(strlit "msg")to_create route_body=true /\route_keeps_local(strlit "msg")to_child creation_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Q8h.

Module QVj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.

Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import QaO Qvi Q0g QvM QbyQ Qbpp Qn9.
Local Opaque guest_table guestAst evaluate route_body creation_body create_route.
Import Q8h Qr0 Qh5.
Lemma timed_wrapper_pointer {F} ds mark body goal (start last:state 64 F) msg:
unique_route ds mark body goal ->route_keeps_local(strlit "msg")ds body=true ->code start=guest_table ->
reached QG.entry_call start goal last ->has_word last(strlit "msg")msg ->
exists en,clock last<=clock en /\ reached QG.entry_call start body en /\has_word en(strlit "msg")msg.
Proof.
intros U K C At Msg;destruct(recover_route _ _ _ _ _ _ U C At) as(en & R & Steps).
exists en;split;[exact(lexical_clock _ _ _ _ _ Steps)|split;[exact R|]].
unfold has_word in *;rewrite <-(routed_local _ _ _ _ _ en last U K (path_code _ _ C _ _ R) Steps);exact Msg.
Qed.
Theorem routed_message_extent {F}(start s:state 64 F) ptr lower:mapped start ->earlier_constructors start lower ->
lower<=clock s ->reached QG.entry_call start route_body s ->has_word s(strlit "msg")ptr ->w2n ptr+176<=scratchStart.
Proof.
intros Map Constructors Low Site Msg.
destruct(timed_message_operand _ _ _ _ _ _ _ _ route_callers (proj1 Map) Site Msg) as(p & u & Time & Calls & At & Arg & Same).
destruct Calls as[<-|[<-|[]]].
- assert(Env:forall x,reached QG.entry_call start system_constructor x ->clock u<=clock x ->mapped x /\guest_arenas x).
{ intros x Rx Earlier;split;[split;[exact(path_code _ _ (proj1 Map) _ _ Rx)|rewrite(reached_domain _ _ _ _ Rx);exact(proj2 Map)]|exact(Constructors _ x (or_introl eq_refl) Rx ltac:(lia))]. }
destruct(proj1(local_system_message_funded start u ptr (proj1 Map) At Arg Env)) as(hp & fp & sp & _ & Ord & End & _);unfold ordered_arenas in Ord;lia.
- destruct(local_transaction_region_at_call start u ptr Map ltac:(intros x Rx Earlier;exact(Constructors _ x (or_intror eq_refl) Rx ltac:(lia))) At Arg)
as(hp & fp & sp & _ & Ord & End);unfold ordered_arenas in Ord;lia.
Qed.
Theorem process_message_extent {F}(start s:state 64 F) msg lower:mapped start ->earlier_constructors start lower ->
lower<=clock s ->reached QG.entry_call start process_body s ->has_word s(strlit "msg")msg ->w2n msg+176<=scratchStart.
Proof.
intros Map Constructors Low Site Msg.
destruct(timed_message_operand _ _ _ _ _ _ _ _ process_callers (proj1 Map) Site Msg) as(p & u & Time & Calls & At & Arg & Same).
destruct msg_routes_keep_pointer as(Ord & Cre & Child);destruct Calls as[<-|[<-|[]]].
- destruct(timed_wrapper_pointer _ _ _ _ start u msg child_route_checked Child (proj1 Map) At Arg) as(en & Before & Entry & Ptr).
destruct(timed_message_operand _ _ _ _ _ _ _ _ creation_callers (proj1 Map) Entry Ptr) as(q & z & Early & [<-|[]] & Visit & Z & _).
destruct(timed_wrapper_pointer _ _ _ _ start z msg create_route_checked Cre (proj1 Map) Visit Z) as(rt & Earlier & Rt & Word).
exact(routed_message_extent start rt msg lower Map Constructors ltac:(lia) Rt Word).
- destruct(timed_wrapper_pointer _ _ _ _ start u msg ordinary_route_checked Ord (proj1 Map) At Arg) as(rt & Earlier & Rt & Word).
exact(routed_message_extent start rt msg lower Map Constructors ltac:(lia) Rt Word).
Qed.
End QVj.

Module Qwo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme ProtectedGlobal Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QcC Qcv.
Import Qaa Qe6 QnY Qiz QiE Ql1 QtL QlD Qio QbP QnW Qah.
Import Qoh Qsu QsD QiP QaO QgY.
Import Qaf Qbf QbF.
Import Qs8 Qai Qsv QbJ.
Import Qdv Qd8 Qda Qbi Qat Qot Qae QjM.
Import alignment.

Import QcN QeO Qaq QyM QaR QhW Qac QU Qcz.
Definition opening_entry_observer (p:prog 64):=match p with
|Dec _ _ _ (DecCall k One f _ _) =>bool_decide(k=strlit "child") && bool_decide(f=strlit "frame_new")
|_=>false end.
Example opening_entry_excludes_writers:forallb(excluded_entry opening_entry_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_entry_excludes_setup:forallb(excluded_entry opening_entry_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem opening_entry_arenas {F}(start s:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_open_body s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U P At Bound.
refine(paired_source_arena opening_entry_observer start s frame_open_body lower opening_entry_excludes_writers opening_entry_excludes_setup
eq_refl eq_refl _ _ _ M B U P eq_refl At Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.


Lemma opening_uses_clock {F}(s t:state 64 F) v:
evaluate(frame_open_body,s)=(Some(panSem.Return v),t) ->clock t<clock s.
Proof.
intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val & z & _ & Bind & ->).
exact(returning_binding_consumes_clock _ _ _ _ _ _ _ _ Bind).
Qed.
Theorem wrapper_frame_record {F}(start s t:state 64 F) body frame lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
(body=process_body \/body=creation_body) ->reached QG.entry_call start body s ->
evaluate(body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
frame_record frame.
Proof.
intros M B U P Kind At Run Time.
assert(Origin:exists en opened,reached body s frame_open_body en /\
evaluate(frame_open_body,en)=(Some(panSem.Return(ValWord frame)),opened)).
{ destruct Kind as[->| ->].
- destruct(process_open_origin _ s s t frame (path_code _ _ (proj1 M) _ _ At) (reached_root _ _) Run)
as(en & opened & Reach & Call & _);exists en,opened;auto.
- destruct(created_open_origin _ s s t frame (path_code _ _ (proj1 M) _ _ At) (reached_root _ _) Run)
as(mid & (en & opened & Reach & Call & _) & _);exists en,opened;auto. }
destruct Origin as(en & opened & Reach & Call).
pose proof(inner_exit_after_outer _ _ _ _ Reach)as Bound;rewrite Run,Call in Bound;cbn [snd]in Bound.
pose proof(opening_uses_clock _ _ _ Call)as Strict.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
destruct(opening_entry_arenas start en (lower+1) M B U P Site ltac:(lia))
as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Ord & End & _).
assert(Arena:frame_arena en)by(exists fp,sp;auto).
destruct(open_returns_record _ _ _ (path_code _ _ (proj1 M) _ _ Site) Arena Call)as(ptr & R & Record).
injection R as ->;exact Record.
Qed.
End Qwo.

Module QS5.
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
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Definition system_mark_key:=strlit "system_mark".
Definition output_scratch:=panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 80)]):exp 64.
Definition system_capture k sh e:=match sh with One=>bool_decide(k=system_mark_key) && operand_eq e output_scratch|_=>false end.
Definition system_guard (e:exp 64):=match e with Cmp NotEqual(Var Local k)(panLang.Const w)=>bool_decide(k=system_mark_key) && bool_decide(w=n2w 0)|_=>false end.
Lemma system_guard_eq e:system_guard e=true ->e=nonzero_guard system_mark_key.
Proof.
unfold system_guard;repeat match goal with |- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as (A & B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Inductive system_phase:=unseen|captured|guarded.
Definition keep_decl phase k:=if bool_decide(k<>system_mark_key /\k<>strlit "out") then phase else unseen.
Definition keep_left phase p:=if framed system_mark_key p && framed(strlit "out") p then phase else unseen.
Definition capture_phase phase k sh e:=if system_capture k sh e then captured else keep_decl phase k.
Definition guard_phase phase e:=match phase with captured=>if system_guard e then guarded else unseen|_=>unseen end.
Definition system_checked_call phase f (args:list(exp 64)):=match args with [Var Local k]=>
if bool_decide(f=strlit "scratch_release" /\k=system_mark_key) then match phase with guarded=>true|_=>false end else true|_=>true end.
Fixpoint system_checked phase(p:prog 64):=match p with
|Dec k sh e q=>system_checked(capture_phase phase k sh e)q
|If g a b=>system_checked(guard_phase phase g)a &&system_checked unseen b
|Seq a b=>system_checked phase a &&system_checked(keep_left phase a)b
|While _ q=>system_checked unseen q
|DecCall _ _ f args q=>system_checked_call phase f args &&system_checked unseen q
|panLang.Call(Some(_,Some(_,(_,q)))) f args=>system_checked_call phase f args &&system_checked unseen q
|panLang.Call _ f args=>system_checked_call phase f args
|_=>true end.
Definition system_entry (d:funname*(list(varname*shape)*(prog 64*shape))):=system_checked unseen(fst(snd(snd d))).
Example all_system_releases_guarded:forallb system_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma system_check_callee {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
QJ.entry_call s f args b ls sh ->system_checked unseen b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof all_system_releases_guarded as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt)))) in Check;[exact Check|exact Found].
Qed.
Local Opaque guest_table evaluate.
Section Observed.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition observed phase(s:state 64 F):=match phase with unseen=>True|_=>
exists out w capture sh q,reached root start(Dec system_mark_key sh output_scratch q)capture /\
has_word capture(strlit "out")out /\gas_cell capture out 80=panSem.Word w /\has_word s(strlit "out")out /\has_word s system_mark_key w /\(phase=guarded ->w<>n2w 0) end.
Lemma preserve_observed phase (s u:state 64 F):
FLOOKUP(locals u)system_mark_key=FLOOKUP(locals s)system_mark_key ->
FLOOKUP(locals u)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->observed phase s ->observed phase u.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros L O (out & w & st & sh & q & At & K & Cell & Out & M & N);
exists out,w,st,sh,q;unfold has_word in *;rewrite L,O;auto 8.
Qed.
Lemma capture_observed phase k sh e q (s:state 64 F) v:
reached root start(Dec k sh e q)s ->eval s e=Some v ->sh=shape_of v ->observed phase s ->
observed(capture_phase phase k sh e)(set_var k v s).
Proof.
intros R V Sh Old;unfold capture_phase;destruct(system_capture k sh e) eqn:Q.
- destruct sh;try discriminate Q;apply andb_true_iff in Q as (Key & ReadExpr);apply bool_decide_spec in Key;apply operand_identical in ReadExpr;subst k e.
destruct(shaped_one v(eq_sym Sh)) as (w & ->);destruct(frame_operand_cell _ _ _ _ V) as (out & O & Cell).
exists out,w,s,One,q;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;discriminate.
- unfold keep_decl;destruct(bool_decide _) eqn:Good;[apply bool_decide_spec in Good|exact I].
apply(preserve_observed phase s _);try exact Old;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);intuition congruence.
Qed.
Lemma true_guard_observed phase g (s:state 64 F) w:eval s g=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->
observed phase s ->observed(guard_phase phase g)s.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros G On (out & mark & capture & sh & q & R & K & Cell & O & M & _).
unfold guard_phase;destruct(system_guard g) eqn:Q;[|exact I];apply system_guard_eq in Q;subst g.
exists out,mark,capture,sh,q;split;[exact R|split;[exact K|split;[exact Cell|split;[exact O|split;[exact M|intros _ Z;subst mark]]]]].
cbn [nonzero_guard eval] in G;rewrite M in G;injection G as <-;discriminate On.
Qed.
Theorem system_release_phase p s:code start=guest_table ->reached root start p s ->
exists phase,system_checked phase p=true /\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as (phase & Check & Ob);pose proof(path_code _ _ C _ _ Site) as Code;destruct H;cbn [system_checked] in Check.
+ exists(capture_phase phase x sh e);split;[exact Check|eapply capture_observed;eassumption].
+ exists phase;apply andb_true_iff in Check;tauto.
+ exists(keep_left phase p);apply andb_true_iff in Check;split;[tauto|].
unfold keep_left;destruct(_ && _)%bool eqn:Kept;[apply andb_true_iff in Kept as (K & O)|exact I].
apply(preserve_observed phase s u);[exact(framed_sound _ _ K _ _ _ H I)|exact(framed_sound _ _ O _ _ _ H I)|exact Ob].
+ apply andb_true_iff in Check as (A & B);destruct(negb _) eqn:On.
* exists(guard_phase phase g);split;[exact A|exact(true_guard_observed _ _ _ _ H On Ob)].
* exists unseen;exact(conj B I).
+ exists unseen;split;[exact(system_check_callee s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact(system_check_callee s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
Qed.
End Observed.
Theorem guarded_system_words {F} (start s:state 64 F) scratch frame:
code start=guest_table ->reached QG.entry_call start(release_call(strlit "scratch_release")(scratch_operand system_pair))s ->
pair_words system_pair s scratch frame ->scratch<>n2w 0 /\
exists out capture sh q,reached QG.entry_call start(Dec system_mark_key sh output_scratch q)capture /\
has_word capture(strlit "out")out /\gas_cell capture out 80=panSem.Word scratch /\has_word s(strlit "out")out /\gas_cell s out 88=panSem.Word frame.
Proof.
intros C Site (M & out & O & Fm);destruct(system_release_phase start _ s C Site) as (phase & Q & Ob).
destruct phase;try discriminate Q;destruct Ob as (p & mark & st & sh & q & At & K & Cell & P & Local & NZ).
unfold has_word in M,O,P,Local;change(FLOOKUP(locals s)system_mark_key=Some(ValWord scratch)) in M;rewrite M in Local;injection Local as <-.
rewrite O in P;injection P as <-;split;[exact(NZ eq_refl)|exists out,st,sh,q;auto 7].
Qed.
End QS5.

Module QbGH.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG Qbm QjM QbJ Qwy Q7k QS5 QiO QY QwT.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Example system_mark_definition:
system_mark_dec=Dec(strlit "system_mark")One output_scratch system_guard_seq.
Proof. vm_compute;reflexivity. Qed.
Example system_len_definition:
system_len_dec=Dec(strlit "system_ret_n")One (panLang.Load One(retention_output 48)) system_copy_then_pair.
Proof. vm_compute;reflexivity. Qed.
Example system_guard_definition:
exists g,system_mark_guard=If g system_len_dec panLang.Skip.
Proof. eexists;vm_compute;reflexivity. Qed.
Example system_guard_sequence:
exists q,system_guard_seq=Seq system_mark_guard (panLang.Return q).
Proof. eexists;vm_compute;reflexivity. Qed.

Lemma declaration_child_value {F} key sh e p (s t:state 64 F):
child_run(Dec key sh e p)s p t ->
exists value,eval s e=Some value /\t=set_var key value s.
Proof. intro Edge;inversion Edge;subst;eauto. Qed.
Lemma branch_child_same_state {F} g l r p (s t:state 64 F):
child_run(If g l r)s p t ->t=s.
Proof. intro Edge;inversion Edge;reflexivity. Qed.
Local Opaque system_mark_dec system_guard_seq system_mark_guard system_len_dec system_copy_then_pair.
End QbGH.

Module QaN6.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG Qbm QjM QbJ Qwy Q7k QS5 QiO QY QwT.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbGH QbB Qd8 Qbi QaM Qao.
Local Opaque system_mark_dec system_incorporate_then_mark system_out_tail system_out_bind message_wrapper.

Lemma binding_child_cases {F} key shape f args tail (s t:state 64 F) p:
child_run(DecCall key shape f args tail)s p t ->
(exists ls rt,QJ.entry_call s f args p ls rt /\t=set_locals ls(dec_clock s)) \/
(exists body ls rt value returned,QJ.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),returned) /\
p=tail /\ t=set_var key value(set_locals(locals s)returned)).
Proof.
intro Step;inversion Step;subst;[left;do 2 eexists;split;[eassumption|reflexivity]|right;do 5 eexists;repeat split;try eassumption;reflexivity].
Qed.
Example system_tail_distinct_from_wrapper:system_out_tail<>message_wrapper.
Proof. vm_compute;discriminate. Qed.
End QaN6.

Module Qcvq.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qan Qcv Qck QcK Qju Qax Qnl Qf2 Qdz Qem Qd8 Qbi Qda QcN QtA Qwy Qxm QwT QjM QbJ Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbVN QbGH QaN6 QbB Q7k QiO QaM.

Example retention_keeps_scratch_mark:framed(strlit "system_mark")system_return_copy=true.
Proof. vm_compute;reflexivity. Qed.
End Qcvq.

Module QTB.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG Qbm QjM QbJ Qwy Q7k QS5 QiO QY QwT.
Import QbGH QbB Qd8 Qbi QaM Qao.
Import Parameters.
Import QN QQ QU QJ Qaf Qan Qcv Qck QcK Qju Qax Qnl Qf2 Qdz Qem Qd8 Qbi Qda QcN QtA Qwy Qxm QwT QjM QbJ Qai QG QY Qab.
Import QbVN QbB Q7k QiO QaM.
Import QbGH Qcvq QaN6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem timed_mark_snapshot {F} (start before:state 64 F) out scratch:
code start=guest_table ->reached QG.entry_call start system_copy_then_pair before ->
has_word before(strlit "out")out ->has_word before(strlit "system_mark")scratch ->
exists captured,reached QG.entry_call start system_mark_dec captured /\
clock before=clock captured /\ memory before=memory captured /\has_word captured(strlit "out")out /\gas_cell captured out 80=panSem.Word scratch.
Proof.
intros Code At O S;destruct system_mark_ancestry as(Len & Guard & SeqC & Declaration).
destruct(recover_sole_parent _ _ _ _ _ Len Code At eq_refl) as (a & PA & XA).
destruct(recover_sole_parent _ _ _ _ _ Guard Code PA eq_refl) as (b & PB & XB).
destruct(recover_sole_parent _ _ _ _ _ SeqC Code PB eq_refl) as (c & PC & XC).
destruct(recover_sole_parent _ _ _ _ _ Declaration Code PC eq_refl) as (d & PD & XD).
rewrite system_len_definition in XA.
rewrite system_mark_definition in XD.
destruct system_guard_definition as(g & B);rewrite B in XB.
destruct system_guard_sequence as(q & D);rewrite D in XC.

destruct(declaration_child_value _ _ _ _ _ _ XA) as (len & _ & ->).
pose proof(branch_child_same_state _ _ _ _ _ _ XB) as Same;subst a.
destruct(seq_child_cases _ _ _ _ _ XC) as [[_ ->]|[Impossible _]].
2:{ rewrite B in Impossible;discriminate. }
destruct(declaration_child_value _ _ _ _ _ _ XD) as (mark & Read & ->).
unfold has_word in O,S;cbn [set_var set_locals locals] in O,S;rewrite !FLOOKUP_UPDATE in O,S;injection S as Mark;subst mark.
destruct(frame_operand_cell _ _ _ _ Read) as (ptr & Ptr & Field).
change(FLOOKUP(locals d)(strlit "out")=Some(ValWord out)) in O.
unfold has_word in Ptr;rewrite O in Ptr;injection Ptr as Eq;subst ptr.
exists d;split;[exact PD|split;[reflexivity|split;[reflexivity|split;[exact O|exact Field]]]].
Qed.

Theorem system_incorporation_parent {F} (start mark:state 64 F) out:
code start=guest_table ->reached QG.entry_call start system_mark_dec mark ->
has_word mark(strlit "out")out ->
exists entry returned before,
reached QG.entry_call start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
reached QG.entry_call start system_incorporate_then_mark before /\
has_word before(strlit "out")out /\ clock before=clock returned /\
evaluate(system_incorporate_call,before)=(None,mark) /\memory before=memory returned /\globals before=globals returned.
Proof.
intros C At Out;destruct system_output_ancestry as (Inc & SeqC & Bind).
destruct(recover_sole_parent _ _ _ _ _ Inc C At eq_refl) as (before & P0 & X0).
destruct(recover_sole_parent _ _ _ _ _ SeqC C P0 eq_refl) as (cont & P1 & X1).
destruct(recover_sole_parent _ _ _ _ _ Bind C P1 eq_refl) as (call & P2 & X2).
rewrite system_incorporate_shape in X0;destruct(seq_child_cases _ _ _ _ _ X0) as [[Bad _]|[_ Incorporated]].
{ unfold system_incorporate_call in Bad;rewrite system_mark_definition in Bad;discriminate Bad. }
assert(IncAt:reached QG.entry_call start system_incorporate_call before).
{ rewrite system_incorporate_shape in P0;eapply reached_child;[exact P0|apply seq_left_run]. }
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1) as [[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct system_binding_shape as(args & Shape);rewrite Shape in X2.
pose proof(path_code _ _ C _ _ P2) as CallCode.
destruct(binding_child_cases _ _ _ _ _ _ _ _ X2) as [(ls & rt & Entry & _)|(body & ls & rt & value & returned & Entry & Exec & _ & ->)].
{ destruct Entry as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl L) as Eq.
exact(False_rect _ (system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl Look) as ->.
unfold has_word in Out;rewrite(framed_sound (strlit "out") system_incorporate_call eq_refl _ _ _ Incorporated Logic.I) in Out.
cbn [set_var set_locals locals] in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as Eq;subst value.
exists(set_locals ls(dec_clock call)),returned,(set_var(strlit "out")(ValWord out)(set_locals(locals call)returned)).
repeat split;try assumption;try reflexivity.
rewrite Shape in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
Qed.
Theorem system_restore_packet_path {F} (start s:state 64 F) scratch frame:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(scratch_restore system_pair)s ->
unpaired_releases_from QG.entry_call start (clock s+1) ->
saved_pair_words QG.entry_call start (clock s+1) ->
eval s(scratch_operand system_pair)=Some(ValWord scratch) ->
eval s(frame_operand system_pair)=Some(ValWord frame) ->

exists out entry returned incorporated finish,
reached QG.entry_call start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
reached QG.entry_call start system_incorporate_then_mark incorporated /\
has_word incorporated(strlit "out")out /\clock s<=clock finish /\clock incorporated=clock returned /\
evaluate(system_incorporate_call,incorporated)=(None,finish) /\
memory incorporated=memory returned /\globals incorporated=globals returned /\
gas_cell finish out 80=panSem.Word scratch /\gas_cell finish out 88=panSem.Word frame.
Proof.
intros M B At Prior Saved S Fm.
destruct(retained_system_mark_cells start s M B At Prior Saved)
as (before & out & entry & returned & Entry & Run & Time & Parent & CopySite & Copy & Out & OutS & Keep).
destruct(pair_at_input system_pair s scratch frame S Fm) as (Mark & p & P & Cell).
unfold has_word in P,OutS;rewrite OutS in P;injection P as Eq;subst p.
assert(SavedMark:has_word before(strlit "system_mark")scratch).
{ unfold has_word in Mark|-*;rewrite <-(framed_sound _ _ retention_keeps_scratch_mark _ _ _ Copy Logic.I);exact Mark. }
pose proof(evaluate_clock _ _ _ _ Copy) as CopyClock.
destruct(timed_mark_snapshot start before out scratch (proj1 M) Parent Out SavedMark)
as (finish & Cap & Tm & Mem & OutFinish & Field).
destruct(system_incorporation_parent start finish out (proj1 M) Cap OutFinish)
as (en & ret & inc & En & Body & IncAt & BoundOut & SameClock & IncRun & Memory & Globals).
exists out,en,ret,inc,finish;repeat split;try assumption;try lia.
unfold gas_cell in *;rewrite <-Mem,<-(Keep 88 (or_intror eq_refl));exact Cell.
Qed.
End QTB.

Module Qh2.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaf QJ Qbo QbK QaG QaV QmA QbZ QbB Qau Qaq Qaa.

Import Qdj QeX.
Local Opaque evaluate guest_table.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).

Import Qax.
Local Abbreviation builder_body := (function_body guestFn_update_builder_from_tx).
Definition builder_readers:=map strlit ["htab_item";"memeq";"u256_eq"].


Definition listed_builder_call (names:list mlstring) f:=existsb(fun name=>bool_decide(f=name))names.




Example builder_decl:FLOOKUP guest_table(strlit "update_builder_from_tx")=Some([],(builder_body,One)).
Proof. vm_compute;reflexivity. Qed.
End Qh2.

Module QTS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qah Qid QbB ProtectedGlobal.
Open Scope N_scope.
Definition incorporation_functions:=Eval vm_compute in
grow_preparation 24 [strlit "incorporate_tx_into_block"].
End QTS.

Module QqZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qf8 Qag Qac QeX QJ Qaf QN QT QG QaG Qf3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition loop_control (p:prog 64):=match p with panLang.Break|panLang.Continue=>true|_=>false end.
Lemma loop_control_cell {F} root (s:state 64 F) a p:loop_control p=true ->normal_cell root s a p.
Proof.
destruct p;cbn [loop_control];try discriminate;intros _ u t r At Call _;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call;injection Call as <- <-;reflexivity.
Qed.
Section FrameChecker.
Variable writer:funname->bool.
Fixpoint returning_tree (depth:nat)(name:funname):bool:=
if writer name then true else match depth with
|O=>false
|S k=>match FLOOKUP guest_table name with
|Some(_,(body,_))=>effect_body loop_control(fun _ _=>false)(returning_tree k) body
|None=>false end end.
Lemma returning_tree_sound {F} root (s:state 64 F) a:
code s=guest_table ->returning_cell_calls root s a writer ->
forall depth,returning_cell_calls root s a (returning_tree depth).
Proof.
intros C Frontier depth;induction depth as[|d IH];intros f vs body ls rt Allowed Lookup u t ret At Call;
cbn [returning_tree]in Allowed;destruct(writer f)eqn:W.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- discriminate Allowed.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- destruct(FLOOKUP guest_table f)as[[params [p sh]]|]eqn:Decl in Allowed;[|discriminate Allowed].
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_effect_body root s a C loop_control (fun _ _=>false)(returning_tree d)
IH (loop_control_cell root s a) ltac:(intros;discriminate) p Allowed u t _ At Call I).
Qed.
End FrameChecker.
Import Qdj Qno.
End QqZ.

Module Qdd.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbB Qbi Qaf QU Qai QbJ QjM QiO QS5 QY QaG Qf3 Qio QeP QHe Qga Qdj QTB QbZ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qfd Qcs QcH Qie Qae QZ Qad QTS Qaa QcA.
Import SourceSemantics.
Import QhW Qwo QqZ Qkr QaR Qcz QuQ QeX Qac Qak Qav Qaq.
Definition captured_frame_packet {F}(s:state 64 F) frame :=
exists sp fp,gas_cell s frame 208=panSem.Word sp /\gas_cell s frame 224=panSem.Word fp /\
w2n sp<=scratchEnd /\aligned 3 sp /\safe_frame_mark sp fp.
Local Opaque guestAst.
End Qdd.
