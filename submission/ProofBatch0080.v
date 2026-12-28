From Candidate Require Import ProofBatch0079 ProofBatch0035 ProofBatch0054 ProofBatch0057 ProofBatch0067 ProofBatch0000 ProofBatch0009 ProofBatch0073 ProofBatch0036 ProofBatch0074 ProofBatch0014 ProofBatch0013 ProofBatch0005 ProofBatch0041 ProofBatch0055 ProofBatch0018 ProofBatch0004 ProofBatch0063 ProofBatch0043 ProofBatch0051 ProofBatch0047 ProofBatch0044 ProofBatch0012 ProofBatch0070 ProofBatch0078 ProofBatch0062 ProofBatch0020 ProofBatch0072 ProofBatch0023 ProofBatch0069 ProofBatch0056 ProofBatch0058 ProofBatch0071 ProofBatch0076 ProofBatch0077 ProofBatch0053 ProofBatch0068 ProofBatch0015 ProofBatch0030 ProofBatch0046 ProofBatch0006 ProofBatch0042 ProofBatch0022 ProofBatch0038 ProofBatch0049 ProofBatch0026 ProofBatch0024 ProofBatch0034 ProofBatch0001 ProofBatch0037 ProofBatch0003 ProofBatch0007 ProofBatch0011 ProofBatch0016 ProofBatch0045 ProofBatch0061 ProofBatch0025 ProofBatch0028 ProofBatch0027 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0066 ProofBatch0059 ProofBatch0019 ProofBatch0010 ProofBatch0033 ProofBatch0031 ProofBatch0008 ProofBatch0017 ProofBatch0032 ProofBatch0065 ProofBatch0060 ProofBatch0064 ProofBatch0075.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src Require combin.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Lia ZArith.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Sorting Require Permutation.

Module QbWY.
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

Import QaC5 Qcyr Q5i QaoS Qaq Qgh Qc5 QwC QdR QAJ QnI QQ Qtk Qaw Qas QaQ Qaf Qad QY Qac QbE.

Import Qb2.
Lemma beacon_link_frame {F}(s t:state 64 F)msg off:
state_frame t=state_frame s ->linked_slot s msg off ->linked_slot t msg off.
Proof.
intros E Link hp H;change(heap_ptr_at(state_frame t)hp)in H;rewrite E in H.
destruct(Link hp H)as(r & Slot & Row);exists r;split;[|exact(truncate_row_frame s t hp r E Row)].
unfold gas_cell;rewrite(f_equal (@memory 64 F)E:memory t=memory s);exact Slot.
Qed.

Theorem beacon_rollback_call {F}(head s t:state 64 F)child bs pl rows n bo arr tx log buf cell dir msg fence first floor owns bound account storage:
mapped s ->has_word s(strlit "child")child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
driver_orders bs pl bo msg tx head s ->child_access_rows s bound child account storage ->
child_message_links s child msg ->frame_record child ->
evaluate(rollback_child_call,s)=(None,t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t /\
driver_orders bs pl bo msg tx head t /\linked_slot t msg 152 /\linked_slot t msg 160.
Proof.
intros M Ch Cover Inv Orders Access Links Fr Call.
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
destruct(beacon_rollback_orders head en last child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Name Cover
(beacon_runtime_frame s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Inv)
(driver_orders_memory bs pl bo msg tx head s en eq_refl Orders)
(beacon_link_frame s en msg 152 eq_refl AA)(beacon_link_frame s en msg 160 eq_refl AK) Links Fr Body)as(Post & Q & AA' & AK').
set(u:=set_locals(locals s)last).
split;[exact(beacon_runtime_frame last u bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Post)|].
split;[exact(driver_orders_memory bs pl bo msg tx head last u eq_refl Q)|exact(conj(beacon_link_frame last u msg 152 eq_refl AA')(beacon_link_frame last u msg 160 eq_refl AK'))].
Qed.
End QbWY.

Module Qp5.
Import Qa5y QaGx QaY1 Qap.
Import Qt9 QaW.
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

Import QaC5 Qcyr Q5i QaoS Qaq Qgh Qc5 QwC QdR QAJ QnI QQ Qtk Qaw Qas QaQ Qaf Qad QY Qac QbE.


Import QbWY Qcyn Qlp Qby Qae QZ Qwu QaK Qbn.
Import Parameters.
Open Scope N_scope.
Section Accounting.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Definition beacon_state (s:state 64 F):=
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s /\
driver_orders bs pl bo msg tx head s.

Lemma beacon_heap_transfer(s t:state 64 F):
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
beacon_state s ->beacon_state t.
Proof.
intros M D B Keys St Words ((Tables & Catalog & Storage) & Orders).
pose proof Tables as(hp & os & fs & ws & H & A & Max & _).
change(w2n hp<=scratchStart)in Max.
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Words;lia).
destruct(catalog_from_older_heap s t hp bs pl rows n bo arr tx log buf cell dir floor(w2n fence)msg fence first owns
M D B Keys H Low (fun _ _ W=>or_introl W) Tables Catalog)as(T' & C').
split;[|exact(driver_orders_low head s t bs pl rows n bo arr tx log buf msg fence first packet stop hp H Low Tables Orders)].
split;[exact T'|split;[exact C'|]].
apply(beacon_storage_keep s t bs tx buf arr msg fence first owns Tables Storage D B).
- intros h P;unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact P.
- exact St.
- intros h P a L _;pose proof(eq_trans(eq_sym H)P)as E;injection E as <-;exact(Low a L).
Qed.

Lemma beacon_failed_accounting(s t:state 64 F)parent r:
mapped s ->active_child s parent ->frame_record parent ->
evaluate(failed_accounting,s)=(r,t) ->beacon_state s ->beacon_state t.
Proof.
intros M Act (Low & High & _) Run Inv.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(beacon_heap_transfer s t M D B (fun k _=>failed_accounting_key s t r k(proj1 M)Run)
(failed_accounting_key s t r _ (proj1 M)Run));[|exact Inv].
intros a Bound;apply(failed_accounting_frame s t parent r(proj1 M)Act Run a).
intros i I E;subst a;unfold accounting_slots in I;cbn in I.
change(w2n parent+280<=2965299200)in High;change(dimword 64)with 18446744073709551616 in *.
rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.







End Accounting.
End Qp5.

Module QaGY.
Import Qa5y QaGx QaY1 Qap.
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
Import QZ QN QT QU QQ Qad Qa3 QaJ QY Qa2 Qar QaS QaX Qam QbU Qbd Qbe Qaw Qbn QkN Qjm QuG Qia QaH Qeh Qg0 Qas QHq QbeJ Qcyo Qcyp Qlz Qby QbV Qtd QkC QbL QaW Qb2 Qp5 Qgo Qfe.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_tx_delete {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
(exists h row,heap_ptr_at s h /\table_address row=tab /\truncate_row s h row) ->
has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M ((Tables & Cat & Prot & hs & st & Hs & Nx & Rst & Upper) & (Warm0 & Fields) & Old) Spec Mut Slot (hq & row & Hq & Erow & Trunc) Arg Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s tx spec r ->reusable_instance_ready s hp r ->linked_or_empty s r).
{ intros _ hp r _ ((_ & At) & _) Ready;rewrite Slot in At.
assert(r=row)by(apply(reusable_address_unique s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(reserved_linked_delete s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).

destruct Tables as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
destruct Cat as(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(OS:os=old).
{ apply(bound_reusable_rows_unique s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(bound_reusable_rows_unique s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(row_binding_member s tx _ _ spec T Spec)as(pre & r & post & Eq & Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_ & At) & _);rewrite Slot in At;injection At as Addr.
assert(ArgR:has_word s(strlit "t")(table_address r))by(congruence).
destruct(deleted_member_keeps_directory s t hp dir parts records zones r index bs tx(old++fresh)(w2n fence) ret M Dir Reads (Sep r I) I Name Ready Apart Live ArgR Run)
as(DirT & IxT & NameT & ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(linked_member_delete s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(unsuccessful_deletion_preserves_frame s t ret (proj1 M)Run Miss)as E.
destruct Live as(L & W & Wide & Content);apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal (@memory 64 F)E:memory t=memory s). }
assert(GroupT:reusable_instance_group t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(runtime_mutated_member s t hp reg (old++pre) r post Group Unique Dom Byte (runtime_delete_writes s t r hp ret Live(proj1 M)ArgR Run)New)). }

pose proof(w2n_lt hp)as Hdim.
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(represents_list_kept s t bs _ old 80 Dom ltac:(lia) block_offsets);[intros;apply(Words bs 80);[apply Cover;left;left;left;auto|assumption]|exact B]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(represents_list_kept s t tx _ fresh 72 Dom ltac:(lia) tx_offsets);[intros;apply(Words tx 72);[apply Cover;left;right;auto|assumption]|exact T]. }
assert(hs=hp)by(unfold heap_ptr_at in Hs;rewrite Hp in Hs;now injection Hs);subst hs.
pose proof(Prot hp old fresh st Hp B T(fun q J=>proj1(proj1 Group q J))Nx Rst)as(_ & Protect & _).
assert(RstV:instance_ready t hp st).
{ destruct Rst as(L & W & Wide & Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes st)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros b len x Seg Within;apply(runtime_delete_writes s t r hp ret Live(proj1 M)ArgR Run).
intros(c & k & Hit & Cont).
pose proof(Protect c k b len (or_intror(or_intror(ex_intro _ r(conj I Hit))))Seg).
unfold segment_apart,contained_word in *;lia. }
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st))).
{ rewrite(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 10)(function_body guestFn_htab_del)
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run);exact Nx. }
assert(Storage:storage_index_protected t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' hp ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->reusable_instance_ready t hp r)by(intros qq II;exact(proj1(proj1 GroupT qq II))).

assert(Eo:old'=old).
{ refine(eq_sym(reusable_rows_unique t hp hp' bs _ old old' Bot B' _ _));[intros qq II;apply Rv;apply in_or_app;now left|intros qq II;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(reusable_rows_unique t hp hp' tx _ fresh fresh' Bft T' _ _));[intros qq II;apply Rv;apply in_or_app;now right|intros qq II;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp B T(fun r I=>proj1(proj1 Group r I))Nx Rst). }

split.
- split;[exact After|split;[|split;[exact Storage|exists hp,st;exact(conj(proj1 DirT)(conj Nt(conj RstV Upper)))]]].
exists hp,parts,records,zones,old,fresh,index.
refine(conj(proj1 DirT)(conj DirT(conj Bot(conj Bft(conj GroupT(conj _ _)))))).
+ exact(mutable_delete_keeps_fresh s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong (or_intror(conj eq_refl eq_refl)) Fit (proj1 M)ArgR Run).
+ exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions ReadsT))))))))))).
- split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold contained_word in *;lia].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros x E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.

Lemma journal_mutable_spec off:List.In off [16;32;48;64] ->
exists spec,List.In spec tx_rows /\~List.In(record_offset spec)[8;24;40;56] /\record_offset spec=off.
Proof.
intros [<-|[<-|[<-|[<-|[]]]]].
- exists(Build_record_table 16 20 24 32).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 32 20 24 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 48 32 32 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 64 52 56 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
Qed.
End QaGY.

Module QbpX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qam Qad QY QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Import QsM QiL Qia.
Import SourceSemantics.
Import QN QQ QY Qad.
Local Opaque evaluate guest_table.

Import QaQ QbL Qbe Qb2 QaGY QkA Qac.
 
Lemma undo_region {F}(en fin:state 64 F)bs tx msg fence first owns b len tab key rv hp r:
runtime_tables_owning en bs tx msg fence first owns ->owns b len ->
mapped en ->heap_ptr_at en hp ->table_address r=tab ->truncate_row en hp r ->
((exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word tab) \/
(forall c k,instance_segments r c k ->segment_apart b len c k)) ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,has_word en(strlit "value")value /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
forall a,contained_word b len a ->memory fin a=memory en a.
Proof.
intros(h & old & fresh & warm & H & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _ & Bounds)
O M P Addr (Ready & _) Hit T K Run a A.
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
assert(Clear:forall c k,instance_segments r c k ->segment_apart b len c k).
{ destruct Hit as[(off & Ioff & Slot)|Cl];[|exact Cl].
destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq);subst off.
destruct(row_binding_member en tx _ _ spec Tx Tin)as(pre & item & post & Fresh & ((_ & Sl) & _)).
rewrite Slot in Sl;injection Sl as S.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Gr item I)as(R & Apart).
assert(item=r)by(apply(reusable_address_unique en hp hp item r R Ready);congruence).
subst item;intros c k Seg;exact(Apart b len c k O Seg). }
rewrite <-Addr in T.
destruct Run as[Del|(v & V & SetRun)].
- apply(runtime_delete_writes en fin r hp rv Ready(proj1 M)T Del).
intros(c & k & HitSeg & W);pose proof(Clear c k HitSeg);unfold contained_word,segment_apart in *;lia.
- apply(separated_row_set_word en fin hp r key v rv a Ready P Lim M T K V SetRun).
destruct(Bounds b len O)as(L & N & E).
exists b,len;split;[exact L|split;[exact N|split;[exact E|split;[|exact A]]]].
apply(proj1(apart_as_segments (fun b' len'=>b'=b /\len'=len) r));[|auto].
intros b' len' c k [-> ->];exact(Clear c k).
Qed.

Import QoG QaRz.
Definition undo_clear {F}(x:state 64 F)tx log b len:=
forall e w en snap count hp r v,
state_frame e=state_frame x ->has_word e(strlit "snap")snap ->
eval(set_locals(locals e)x)restore_arg=Some(ValWord snap) ->
witer QiL.journal_guard journal_body e w ->eval w QiL.journal_guard=Some(ValWord v) ->v<>n2w 0 ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
gas_cell w(journal_slot log(count-n2w 1)%w)0=Word(table_address r) ->
heap_ptr_at en hp ->truncate_row en hp r ->table_bytes r=32 ->
~(exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word(table_address r)) ->
forall c k,instance_segments r c k ->segment_apart b len c k.

Definition reserved_undo_words {F}(x y:state 64 F)bs tx msg fence first log:=
forall owns,runtime_tables_owning x bs tx msg fence first owns ->
forall b len,owns b len ->undo_clear x tx log b len ->
forall a,contained_word b len a ->memory y a=memory x a.

Lemma undo_words_frame {F}(x y z:state 64 F)bs tx msg fence first log:
state_frame z=state_frame y ->reserved_undo_words x y bs tx msg fence first log ->
reserved_undo_words x z bs tx msg fence first log.
Proof.
intros Same Keep owns Rx b len O Clear a A.
rewrite(f_equal(@memory 64 F)Same:memory z=memory y);exact(Keep owns Rx b len O Clear a A).
Qed.

Lemma undo_words_same {F}(x y:state 64 F)bs tx msg fence first log:
state_frame y=state_frame x ->reserved_undo_words x y bs tx msg fence first log.
Proof. intros Same owns Rx b len O Clear a A;exact(f_equal(fun z:state 64 F=>memory z a)Same). Qed.
End QbpX.

Module QOC.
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

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX.
Import QbL QaJ Qeh.

Import QIl QaQ QaH Qar Qad.

 
Theorem runtime_tables_extend {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->
(forall hp old fresh warm,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->forall r,List.In r((old++fresh)++warm) ->apart_from X r) ->
(forall b len,X b len ->88<=w2n b /\24<=len /\forall hp,heap_ptr_at s hp ->w2n b+len<=w2n hp) ->
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds) Apart Inside.
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G)]|split;[exact ND|]].
- intros r I;destruct(proj1 G r I)as(R & A);split;[exact R|].
intros b n c k[O|Xx]Seg;[exact(A b n c k O Seg)|exact(Apart h os fs ws H Bl Tr Wa G r I b n c k Xx Seg)].
- intros b n[O|Xx];[exact(Bounds b n O)|destruct(Inside b n Xx)as(L & S & E);exact(conj L(conj S(E h H)))].
Qed.
End QOC.

Module Qc1.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdh Qac Qad Qae.
Open Scope N_scope.


Import QaQ Qad.
Import QOC QkL Qqy.
Definition preserves_reservations {F}(x y:state 64 F)bs tx msg fence first:=
forall owns,runtime_tables_owning x bs tx msg fence first owns ->runtime_tables_owning y bs tx msg fence first owns.

Lemma preserve_reservations_frame {F}(x y:state 64 F)bs tx msg fence first:
state_frame y=state_frame x ->preserves_reservations x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(runtime_tables_heap_frame x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- intros k _;now rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
- intros a _;now rewrite(f_equal(@memory 64 F)Same:memory y=memory x).
Qed.

Lemma join_reservations {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros Rt(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds).
apply(runtime_tables_extend s bs tx msg fence first owns X Rt).
- intros hp old fresh warm P L1 L2 L3 Gr r I.
assert(E1:old=os).
{ apply(reusable_bound_rows_agree s hp h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(reusable_bound_rows_agree s hp h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(reusable_bound_rows_agree s hp h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact(proj2(proj1 G r I)).
- intros b len O;destruct(Bounds b len O)as(L & K & E);split;[exact L|split;[exact K|]].
intros hp P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact E.
Qed.

Import QLT QiL.
Lemma preserve_reservations_trans {F}(x y z:state 64 F)bs tx msg fence first:
preserves_reservations x y bs tx msg fence first ->preserves_reservations y z bs tx msg fence first ->
preserves_reservations x z bs tx msg fence first.
Proof. intros A B owns R;exact(B owns(A owns R)). Qed.

Lemma preserve_reservations_count {F}(x y:state 64 F)bs tx msg fence first(count:word 64):
state_frame y=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock x)) ->
preserves_reservations x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(runtime_tables_heap_frame x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- assert(Gl:globals y=globals x |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Same).
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)(f_equal(@memory 64 F)Same)).
Qed.

Lemma layout_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h stop os fs ws:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->heap_ptr_at t stop ->
aligned 3 stop ->w2n h<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((os++fs)++ws) a ->memory t a=memory s a) ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros (H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & G & _) P Al Span BG TG D B LK owns R.
refine(reserved_tables_across_layout_frame s t bs tx msg fence first h stop owns R H P Al Span BG TG D B _).
intros old fresh warm L1 L2 L3 Gr.
assert(E1:old=os).
{ apply(reusable_bound_rows_agree s h h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(reusable_bound_rows_agree s h h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(reusable_bound_rows_agree s h h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact LK.
Qed.
End Qc1.

Module QOH.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qaw QbI Qh6 Qaj3 QlT QaD Qag QalB Qoy QaiM Qalh Qjz QaH Qao1 Qam Qar Qke Qad Qb2.

Import QY QT QU QQ Qg0 QaJ Qae.

Open Scope N_scope.

Import QeE QxY QaX Qjz QbI Qba1 Qke.
Definition resident_read_key (hp:word 64) r key:=let a:=table_arrays_at r in
resident_table_query(table_address r)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key(table_bytes r).
Lemma widen_resident_read_key hp stop r key:
resident_read_key hp r key ->w2n hp<=w2n stop ->resident_read_key stop r key.
Proof.
intros(Foot & End & Apart) Grow;split;[|split;[lia|exact Apart]].
intros addr Word;destruct(Foot addr Word);split;[lia|assumption].
Qed.
Lemma relocated_resident_read_key {F}(t:state 64 F)stop r keys nodes order key:
let a:=table_arrays_at r in let q:=relocated_row r keys nodes order in
resident_table_query(table_address r)keys(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key(table_bytes r) ->
w2n keys<=w2n stop ->truncate_row t stop q ->resident_read_key stop q key.
Proof.
intros a q (Foot & End & _) Grow ((Base & Width & Str & Min & Ak & An & Ao & Roof & pos & next & live & slots & Lay & Rest) & Shape).
split.
- intros addr Word;destruct(Foot addr Word)as(B & H);split;[lia|exact H].
- split;[change(w2n key+table_bytes r<=w2n stop);lia|].
exact(query_before_arrays t (table_address q) keys nodes order pos (table_bytes q)(table_stride q)(array_capacity(table_arrays_at q))key Lay Foot End).
Qed.
Theorem runtime_resident_read_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_read_key hp r key ->mapped s ->has_word s(strlit "t")(table_address r) ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
resident_read_key stop target key /\table_address target=table_address r /\
table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field Ready Ptr Align Limit Q Map T K V Run.
apply(runtime_read_set_result s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret
(fun stop target=>resident_read_key stop target key)Tables Member Field Ready Ptr Align Limit);try assumption.
- intros;apply(widen_resident_read_key hp);assumption.
- destruct(resident_query_truncate_result s t hp r key value ret Ready Ptr Align Limit Q Map T K V Run)as[Same|(ns & ord & stop & Next & Al & Grown)];[now left|].
destruct(setter_layout_globals s t hp ret Map Ptr Align Limit Run)as(_ & top & H & _ & Span).
unfold heap_ptr_at in H,Next;rewrite Next in H;injection H as <-.
right;exists ns,ord,stop;exact(conj Next(conj Al(conj Grown(relocated_resident_read_key t stop r hp ns ord key Q (proj1 Span) Grown)))).
Qed.
End QOH.

Module QPr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QeS Qar Qam Qad QaS Qa2 Qb8 Qbe QaJ Qa3 QY QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqW QaQ QaH Qaw QbL.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QIA QkL.
Import Qb2.
Import QAt Qaet.
Definition undo_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,heap_ptr_at s hp /\table_address r=dst /\truncate_row s hp r /\journal_key_region hp r key.
Lemma undo_key_at {F}(s:state 64 F)dst key hp r:
undo_key s dst key ->heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
truncate_row s hp r /\journal_key_region hp r key.
Proof.
intros(h & q & H & A & R & K) P E I.
assert(q=r)by(apply(reusable_address_unique s h hp q r(proj1 R)I);congruence).
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.
Import QOH.
Definition resident_tx_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,heap_ptr_at s hp /\table_address r=dst /\truncate_row s hp r /\resident_read_key hp r key.
Lemma resident_tx_key_at {F}(s:state 64 F)dst key hp r:
resident_tx_key s dst key ->heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
truncate_row s hp r /\resident_read_key hp r key.
Proof.
intros(h & q & H & A & R & K) P E I.
assert(q=r)by(apply(reusable_address_unique s h hp q r(proj1 R)I);congruence).
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.

Lemma resident_from_undo {F}(s:state 64 F)dst key:undo_key s dst key ->resident_tx_key s dst key.
Proof.
intros(hp & r & H & A & R & Q);exists hp,r;exact(conj H(conj A(conj R(journal_region_query hp r key Q)))).
Qed.
Theorem resident_tx_tables {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
List.In spec tx_rows ->resident_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Tin Supported D ArgD Key Val Run.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & target & post & Fresh & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
destruct(resident_tx_key_at s dst key hp target Supported Ptr ltac:(congruence) Rt)as(Rq & J).
assert(Ne:forall q,List.In q(front++tail) ->table_address target<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (target::front++tail)
(fun r=>proj2(middle_members front tail target r)) Gr)as Group.
destruct(insert_linked_row_resident s t hp owns target (front++tail) key value ret Rq Group Ne Bounds J Ptr A Max M ltac:(congruence) Key Val Run)
as(top & arrays & P & Al & Span & Origin & Ready & Members & Keep).
pose proof(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members front tail (replace_arrays target arrays)r)) Members)as Final.
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(reusable_bound_rows_agree s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q (proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a (or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,(pre++replace_arrays target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre target post arrays);rewrite <-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(old++(pre++replace_arrays target arrays::post))++warm=front++replace_arrays target arrays::tail)by(unfold front,tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem undo_tables {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
List.In spec tx_rows ->undo_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros Bs Tx Fence M R Spec K.
exact(resident_tx_tables s t bs tx msg fence first spec dst key value ret owns Bs Tx Fence M R Spec (resident_from_undo s dst key K)).
Qed.
End QPr.

Module QbWZ.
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
Import QN QT QU QQ Qad QaJ QY Qa2 Qar QaS Qaw QaH Qg0 QbeJ Qlz QbL Qb2.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qc1 QPr Qhq.
Lemma delete_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
(exists h row,heap_ptr_at s h /\table_address row=tab /\truncate_row s h row) ->
has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->preserves_reservations s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot (hq & row & Hq & Erow & Trunc) Arg Run X Rx.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(join_reservations s bs tx msg fence first base X Rt Rx)as Tables.
apply(runtime_table_restriction t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s tx spec r ->reusable_instance_ready s hp r ->linked_or_empty s r).
{ intros _ hp r _ ((_ & At) & _) Ready;rewrite Slot in At.
assert(r=row)by(apply(reusable_address_unique s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(reserved_linked_delete s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).
exact After.
Qed.

Lemma set_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
undo_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->preserves_reservations s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot Target T K V Run X Rx.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(join_reservations s bs tx msg fence first base X Rt Rx)as Tables.
apply(runtime_table_restriction t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
exact(proj1(undo_tables s t bs tx msg fence first spec tab key value ret owns BsO TxO FenceO M Tables Spec Target Slot T K V Run)).
Qed.
End QbWZ.

Module QdhG.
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
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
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
Import Qtd.
Theorem lookup_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top os fs:
mapped s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=ceiling ->memory t a=memory s a) ->
w2n tx+72<=ceiling ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s hp r) ->
(forall r,List.In r(os++fs) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write TxLow Bl Tr Ready0 RowWords.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(old=os).
{ apply(reusable_rows_unique s hp hp bs _ old os B Bl);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Ready0;apply in_or_app;now left]. }
assert(fresh=fs).
{ apply(reusable_rows_unique s hp hp tx _ fresh fs T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Ready0;apply in_or_app;now right]. }
subst os fs.
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof(proj1 Reads b len Piece);apply Write;lia. }
assert(Ix:instance_ready t top index).
{ pose proof(proj2 Reads index Name Ready)as Cap.
destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];pose proof(Cap b len Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(catalog_reads_before_frame s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End QdhG.

Module Qbny.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qae.
Import QbV.
Import Qh1.
Import Qam.
Import QaJ.
Import Qac.
Import Qby.
Import QaH.
Import Qad.
Import Qth QIl QNE QbL Qjm Qye QpS QJ6 Qu7 Qhz QgZ QiI Qa2 QaS Qa3 Qar QY QaD.

Import Qbh Qtd QaQ Qr2 Qa9C QavQ QaoR Qas QbE QaX QZ.

Import QaC5 QdhG QLT Qdh Qaa QQ.
 
Theorem beacon_lookup_transfer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M (Rt & Cat & P & h & st & H & Nx & Rst & Upper) Lay Hst Al Span BG TG Ac Names Dom Be Early LK.
pose proof Lay as(Hs & AlL & LimL & BsTx & TxEnd & FM & MF & FH & _ & _ & L1 & L2 & L3 & GrL & _).
assert(RL:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 GrL r I))).
split.
- apply(reserved_tables_across_layout_frame s t bs tx msg fence first hp top owns Rt Hs Hst Al Span BG TG Dom Be).
intros o f w O1 F1 W1 G1 a A.
assert(RC:forall r,List.In r((o++f)++w) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 G1 r I))).
assert(E1:old=o)by(apply(reusable_rows_unique s hp hp bs _ old o L1 O1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;left;exact I).
assert(E2:fresh=f)by(apply(reusable_rows_unique s hp hp tx _ fresh f L2 F1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;right;exact I).
assert(E3:warm=w)by(apply(reusable_rows_unique s hp hp msg _ warm w L3 W1);intros r I;[apply RL|apply RC];apply in_or_app;right;exact I).
subst o f w;exact(LK a A).
- assert(Ready:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r)
by(intros r I;apply RL;apply in_or_app;now left).
split.
+ apply(lookup_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst
(proj1 Span) ltac:(lia) BsTx Ac (Names false) Dom Be Early TxEnd L1 L2 Ready).
intros r I b len a Seg C;apply LK;right;right;right;exists r,b,len;split;[apply in_or_app;now left|exact(conj Seg C)].
+ assert(h=hp)by(unfold heap_ptr_at in H,Hs;rewrite Hs in H;now injection H);subst h.
assert(RstV:instance_ready t top st).
{ destruct Rst as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st)_ Live(proj1 Span) W eq_refl Dom Be).
intros b len a Seg C;specialize(Upper b len Seg);unfold contained_word in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
destruct(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log _ msg fence first hp top old fresh warm Lay Hst Al Span BG TG Dom Be LK)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bv & Tv & _ & Gr & _).
assert(Rv:forall r,List.In r(old++fresh) ->reusable_instance_ready t top r)
by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))).
assert(old'=old)by(apply(reusable_rows_unique t hp' top bs _ old' old B' Bv);intros r I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(reusable_rows_unique t hp' top tx _ fresh' fresh T' Tv);intros r I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End Qbny.

Module QcQE.
Import Qa5y QaGx QaY1 Qap.
Import Qc1.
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
Import QZ QN QT QU QQ Qad QY Qar Qam Qaw Qbn Qjm Qia QaH Qas Qby Qtd QkC QaW Qp5 Qgo Qfe.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qv6 Qn4 Qbny Qre QiL QoW Qac Qi4 QBp Qdh.
Theorem beacon_inner_delete {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
state_frame s=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
registered_storage_table prior tab ->w2n msg+176<=w2n tab ->
has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t /\preserves_reservations s t bs tx msg fence first.
Proof.
intros builder G M (Inv & (Warm0 & Fields) & Old)
(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv) Frame Registered Above T Run.
destruct(Cv tab Registered)as(r & Ir & Addr).
destruct(inner_extended_sep w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready & Apart).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:heap_ptr_at s hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(runtime_lookup_layout_frame w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:reusable_instance_ready s hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame w s hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _) Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T,Above.
pose proof(runtime_delete_writes s t r hp ret Rs(proj1 M)T Run)as Writes.
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at in *;rewrite(Qi4.delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;tauto)(proj1 M)Run);exact Hen).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;apply Writes;intros(c & k & Seg & Cin).
pose proof(reusable_table_start s hp r c k Rs Seg);unfold contained_word in Cin;lia. }
assert(LK:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply Writes;intros(c & k & Seg & Cin).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & _ & _ & _ & Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
2:{ refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layen Ht Al (conj(N.le_refl _)Lim) _ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(beacon_lookup_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop)hp hp old fresh warm
M Inv Layen Ht Al (conj(N.le_refl _)Lim) _ _ _ _ D B _ LK).
+ apply Keys;now left.
+ apply Keys;right;now left.
+ apply Keys;cbn;tauto.
+ intros flag;apply Keys;destruct flag;cbn;tauto.
+ intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply Early;unfold contained_word in C;lia|exact Warm0].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
+ intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr builder tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
rewrite <-(Old x E);apply Writes;intros(c & k & Seg & Cin).
pose proof(Apart b len c k (or_introl(or_introl(or_introl Rg)))Seg)as Sp;unfold segment_apart,contained_word in *;lia.
Qed.
End QcQE.

Module QdhH.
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
Import Qdi Qe8 QcU.
Import Qaf Qaa Qcg Qb9 Qacu Qhp QcZ.
Import QabI.
Import QqR QadW Qb7.
Import Qfi Qa0 Qtn Qah QqC.
Import Qr0 QbJ Qai QaO Qawy QdB Qber Qsq Qhy Qa5k QaP Qbes QdO QhW Qcc Qap.
Import Qou QFS QER Qbv.
Import Qaey Q4s.
Import Qaef.
Import QcL QAM.
Import Qak Qav QJr QbGI Qa1w QbQq QbQr.
Import SourceSemantics.
Local Opaque guestAst.
Import QXZ QiX.
Import QaYR QbH Qi1 QYu Q3j QJr Qajn QFS.
Import QbLC Qazu Qb2x QaoG QSP Q5T QoP.
Import Qb9 Qei Qam QcF Qe9 QwK.
Definition before_block(bs b:word 64)(n:N):=w2n b+n<=w2n bs.
Lemma before_block_segments {F}(s:state 64 F)bs tab keys nodes ord pos size stride cap:
w2n bs<=w2n tab ->insertion_table_layout s tab keys nodes ord pos size stride cap ->
separated_segments (before_block bs) tab stride keys nodes ord cap.
Proof.
intros Low ((N0 & O & H) & K & N1 & Rest) b n Bound.
unfold before_block in Bound;unfold table_outside_segment,segment_apart;repeat split;left;lia.
Qed.
End QdhH.

Module QclU.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qcg Qeb.
Import QN6 QNZ Qb2 Qlz.
Import QwG QeQ.
Import QlT QOP QNT QOE QeE QbI Qjz.
Import Q41 QJc Qam Qe9 QPo.
Import QRK Qbh QL5.
Import Q75.
Import Q8i Q7H.
Import QkB QdhH.
Theorem reusable_set_earlier_segment {F}(s t:state 64 F)hp r key value ret base bytes cell:
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(table_address r) ->contained_word base bytes cell ->
memory t cell=memory s cell.
Proof.
intros Ready Heap Limit M T K V Run Low Len Below Own.
pose proof Ready as(B & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Rest).
pose proof Lay as((NF & NO & Bound) & KL & KN & _).
apply(reusable_set_segment s t hp r key value ret Ready Heap Limit M T K V Run base bytes cell Low Len ltac:(lia));[|exact Own].
exact(before_block_segments s (table_address r) (table_address r) _ _ _ pos _ _ _ (N.le_refl _) Lay base bytes Below).
Qed.
End QclU.

Module QagW.
Import Base Classical.
Import words alignment.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbK Qaf Qno.
Open Scope N_scope.

Import combin.
Import Qbo Qbs.
Local Opaque evaluate guest_table.
Lemma mem_stores_unmapped (addr:word 64) dm (Outside:~dm addr) ws:
forall dst m m',mem_stores dst ws dm m=Some m' ->m' addr=m addr.
Proof.
induction ws as[|w ws IH];intros dst m m' E;cbn[mem_stores]in E;[injection E as <-;reflexivity|].
unfold mem_store in E;destruct(classical_dec _)as[Ok|Bad]in E;[|discriminate].
rewrite(IH _ _ _ E),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[contradiction|reflexivity].
Qed.
Lemma unmapped_store_word {F}(s t:state 64 F) e e0 r addr:
~memaddrs s addr ->evaluate(Store e e0,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Out E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[dst]| |]|],(eval s e0)as[val|];try solve[injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[exact(mem_stores_unmapped _ _ Out _ _ _ _ Put)|reflexivity].
Qed.
Lemma unmapped_store_byte {F}(s t:state 64 F) e e0 r addr:
~memaddrs s addr ->evaluate(StoreByte e e0,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Out E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[dst]| |]|],(eval s e0)as[[[w]| |]|];try solve[injection E as <- <-;reflexivity].
unfold mem_store_byte in E;destruct(memory s(byte_align dst));destruct(classical_dec _)as[InD|]in E;injection E as <- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[subst addr;contradiction|reflexivity].
Qed.
Section Footprint.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Layout:~memaddrs start addr.
Lemma run_unmapped_cell (x:prog 64*state 64 F):
reached root start (fst x)(snd x) ->checked_writes (fst x)=true ->
forall r t,evaluate x=(r,t) ->memory t addr=memory(snd x) addr.
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Reach Q r t E.
pose proof(path_code _ _ Code _ _ Reach) as Cs.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->memory v addr=memory u addr).
{ intros q u Step;exact(IH (q,u) (child_decreases _ _ _ _ Step)
(reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
assert(Outside:~memaddrs st addr)by(rewrite(reached_domain _ _ _ _ Reach);exact Layout).
clear IH.
destruct p;try solve [exact(f_equal (fun m=>m addr) (shared_store_memory _ _ _ _ _ _ E))|
exact(f_equal (fun m=>m addr) (shared_read_memory _ _ _ _ _ _ _ E))|
exact(unmapped_store_word _ _ _ _ _ _ Outside E)|exact(unmapped_store_byte _ _ _ _ _ _ Outside E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;
apply bool_decide_spec in Q;subst;exact(f_equal (fun m=>m addr) (zero_output_memory _ _ _ _ _ _ _ E)) end.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [repeat first [solve[injection E as <- <-;reflexivity]|match type of E with context [match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval st e) as [val|] eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ _ B).
- destruct(evaluate(p1,st)) as [o u] eqn:L;pose proof(Desc _ _ (seq_left_run p1 p2 st) _ _ L) as D.
destruct o;[injection E as <- <-;exact D|rewrite(Desc _ _ (seq_right_run _ _ _ _ L) _ _ E);exact D].
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [o u] eqn:B.
pose proof(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
all:refine(eq_trans (Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C B _) _ _ E) D);auto.
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o1 u] eqn:B;pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o1 as [[| | | |val|tag exn|event]|];try solve[injection E as <- <-;exact D].
+ destruct(negb _) in E;[injection E as <- <-;exact D|].
destruct o as [[[[k name]|] handler]|];try solve[injection E as <- <-;exact D].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;destruct k;exact D.
+ destruct o as [[dst [[label [key body]]|]]|];try solve[injection E as <- <-;exact D].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact D].
destruct(FLOOKUP(eshapes st)tag) as [shape|] eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ _ E) D).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
exact(eq_trans(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T) _ _ Tail) D).
Qed.
End Footprint.
Theorem guest_unmapped_cell {F}(s t:state 64 F)p r a:
code s=guest_table ->~memaddrs s a ->checked_writes p=true ->
evaluate(p,s)=(r,t) ->memory t a=memory s a.
Proof. intros C Out Q E;exact(run_unmapped_cell p s a C Out (p,s)(reached_root _ _) Q r t E). Qed.
End QagW.

Module QcQF.
Import Qa5y QaGx QaY1 Qap.
Import Qc1.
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
Import QZ QN QT QU QQ Qad QY Qar Qam Qaw Qbn Qjm QaH Qas Qby Qtd QkC QaW Qp5 Qgo Qfe.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qv6 Qn4 Qbny Qre QiL QoW Qac Qdh.
Import QsM Qke QclU QagW Qbo Qg9 Qkv.
Theorem beacon_inner_set {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab key value ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
state_frame s=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
registered_storage_table prior tab ->w2n msg+176<=w2n tab ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t /\preserves_reservations s t bs tx msg fence first.
Proof.
intros builder G M (Inv & (Warm0 & Fields) & Old)
(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv) Frame Registered Above T K V Run.
destruct(Cv tab Registered)as(r & Ir & Addr).
destruct(inner_extended_sep w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready & Apart).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:heap_ptr_at s hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(runtime_lookup_layout_frame w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:reusable_instance_ready s hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame w s hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _) Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T,Above.
destruct(setter_layout_globals s t hp ret M Hen Al Lim Run)as(Names & top & Ht & Alt & Span).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;destruct(N.le_gt_cases 88(w2n a))as[L0|L0].
- apply(reusable_set_earlier_segment s t hp r key value ret (n2w 88)(w2n msg+176-88)a Rs Hen Lim M T K V Run);
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- assert(Bad:~memaddrs s a)by(rewrite(proj2 M);intros Inside;pose proof(proj1(ordinary_cell a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia).
exact(guest_unmapped_cell s t _ _ a (proj1 M) Bad (checked_fun_lookup _ _ _ _ setter_decl) Run). }
assert(LK:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(separated_row_set_word s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & Lb & Ln & Eb & Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(apart_as_segments _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
2:{ refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layen Ht Alt Span _ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(beacon_lookup_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm
M Inv Layen Ht Alt Span _ _ _ _ D B _ LK).
+ apply Keys;now left.
+ apply Keys;right;now left.
+ apply Keys;cbn;tauto.
+ intros flag;apply Keys;destruct flag;cbn;tauto.
+ intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply Early;unfold contained_word in C;lia|exact Warm0].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
+ intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr builder tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
rewrite <-(Old x E);apply(separated_row_set_word s t hp r key value ret x Rs Hen Lim M T K V Run).
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first b len)by(left;left;exact Rg).
destruct(Bounds b len O)as(Lb & Ln & Eb).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(apart_as_segments _ r)Apart b len (or_introl O))Within)))).
Qed.
End QcQF.

Module QavS.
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

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qvq QVt QbI QcT.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QIA QkL.
Import QbzF Qlz Qb2.
Definition linked_transaction_target {F}(s:state 64 F)(dst:word 64):=
forall hp row,heap_ptr_at s hp ->table_address row=dst ->
reusable_instance_ready s hp row ->linked_or_empty s row.

Theorem bound_transaction_linked_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) spec dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In spec tx_rows ->linked_transaction_target s dst ->
gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & _ & CatalogT & _ & Strong & _) Tin Supported D Fit Query ArgD Key Val Run.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & target & post & Fresh & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(Rq:truncate_row s hp target)by(exact(conj Rt(Supported hp target Ptr ltac:(congruence) Rt))).
assert(Q:forall x,query_words key(table_bytes target)x ->exists b len,other_segments owns(front++tail)b len /\contained_word b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(linked_ordered_insertion s t hp owns front target tail key value ret M ltac:(congruence) Key Val ND Bounds Q ltac:(congruence) Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(reusable_bound_rows_agree s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q (proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a (or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,(pre++replace_arrays target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre target post arrays);rewrite <-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(old++(pre++replace_arrays target arrays::post))++warm=front++replace_arrays target arrays::tail)by(unfold front,tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QavS.

Module QaET.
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
Import Qael QgZ.
Import QavS Qab5 Qb2 Q5y.
Lemma mutable_field_apart {F}(s:state 64 F)tx fs spec dst i:
List.Forall2(represents_block_row s tx)tx_rows fs ->List.NoDup(map table_address fs) ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
gas_cell s tx(record_offset spec)=Word dst ->List.In i [8;24;40;56] ->gas_cell s tx i<>Word dst.
Proof.
intros Bind ND Member Mut Slot Off Same.
assert(Peer:exists peer,List.In peer tx_rows /\ record_offset peer=i).
{ destruct Off as[<-|[<-|[<-|[<-|[]]]]];
first [exists(Build_record_table 8 20 24 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 24 52 56 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 40 52 56 8);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 56 20 24 8);split;[cbn;tauto|reflexivity]]. }
destruct Peer as(peer & InP & Eq).
destruct(List.In_nth_error _ _ Member)as(j & J);destruct(List.In_nth_error _ _ InP)as(k & K).
destruct(bound_row_nth _ _ _ j spec Bind J)as(u & U & (_ & Su) & _).
destruct(bound_row_nth _ _ _ k peer Bind K)as(v & V & (_ & Sv) & _).
rewrite Eq in Sv;rewrite Same in Sv;rewrite Slot in Su.
assert(j=k).
{ apply(proj1(List.NoDup_nth_error _)ND);[apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate|].
rewrite !List.nth_error_map,U,V;cbn;congruence. }
subst k;rewrite J in K;injection K as <-;apply Mut;now rewrite Eq.
Qed.
Theorem registered_transaction_linked_set (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->linked_transaction_target s dst ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,heap_ptr_at t hp /\table_address row=dst /\truncate_row t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply registered_runtime_catalog_apart;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(bound_transaction_linked_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M (proj1 Init) Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
assert(Rdy:truncate_row s hp item)by(exact(conj RR(Supported hp item H ltac:(congruence) RR))).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,query_words key(table_bytes item)x ->exists b len,other_segments extended peers b len /\contained_word b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R)) C). }
assert(Fit:w2n key+table_bytes item<=dimword 64)by congruence.
destruct(linked_insert_preserves_directory s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(table_address item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(mutable_field_apart s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold gas_cell in Same|-*;rewrite (proj2 Tframe) in Same.
+ change(memory s(tx+n2w i)%w=Word(table_address item))in Same;congruence.
+ unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:catalog_protected_region parts records zones packet(w2n stop-w2n packet) ->
catalog_protected_region more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(catalog_warm_rows_after_peer_set s t hp top directory parts records zones more records zones msg Dir Growth (proj1 Span) Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold contained_word in *;lia].
Qed.
End QaET.

Module QcQG.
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
Import QeS Qar QaX Qam Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 QY QQ QU QT.
Open Scope N_scope.
Import QiJ QOG Qby QbV.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqW QaH Qaw QbL QbV Qbn QkL Qds.
Import QIA.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QaW.
Import QPr QaET QaC5 QjV QAt Qaet.
Theorem resident_runtime_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->resident_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M (Runtime & Cat & Prot & hs & st & Hs & Nx & Rst & Upper) Tin Mut Supported D Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(resident_tx_tables s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Reads).
assert(hs=hp)by(unfold heap_ptr_at in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder & SApart & SBuf).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len \/instance_segments st b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|[Ix|Ix]] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(resident_tx_key_at s dst key hp item Supported H ltac:(congruence) RR)as(Rdy & JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(linked_insert_preserves_directory_resident s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value JK Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & Origin & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:instance_ready t top st).
{ destruct Rst as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st))).
{ rewrite(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 10)(function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run);exact Nx. }
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows freshNew).
{ apply(updated_row_bindings t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=old)by(apply(reusable_bound_rows_agree t hp' top bs _ _ _ B' Bot);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(reusable_bound_rows_agree t hp' top tx _ _ _ T' Bft);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
- exact(SApart b len p bytes (or_introl Prefix)Part).
- exact(SApart b len p bytes (or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold segment_apart in *;tauto. }
exists top,more,records,zones,old,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact Bot|split;[exact Bft|]]]].
split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(mutable_field_apart s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold gas_cell in Same|-*;rewrite (proj2 Tframe) in Same.
+ change(memory s(tx+n2w i)%w=Word(table_address item))in Same;congruence.
+ unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** refine(catalog_reads_before_frame s t hp top directory parts more records zones (w2n fence) index Dir Reads _ IndexName (block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto)) IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.

Theorem undo_runtime_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->undo_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M R Spec Mut K.
exact(resident_runtime_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M R Spec Mut (resident_from_undo s dst key K)).
Qed.
End QcQG.

Module QcbC.
Import Qa5y QaGx QaY1 Qap.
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
Import QZ QN QT QU QQ QaJ QY QaS Qam QbU Qbd Qaw Qbn Qas Qtd QkC Qp5 Qgo Qfe.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QPr QcQG.
Theorem beacon_resident_tx_set {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
resident_tx_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M (Pair & (Warm0 & Fields) & Old) Spec Mut Slot Target T K V Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(resident_runtime_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key value ret owns
(fun b len O=>O) M Pair Spec Mut Target Slot T K V Run)as(After & Words).
pose proof(proj1 Pair)as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold contained_word in *;lia].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros x E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.

Theorem beacon_tx_set {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
undo_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M R Spec Mut Slot K.
exact(beacon_resident_tx_set head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret M R Spec Mut Slot (resident_from_undo s tab key K)).
Qed.
End QcbC.

Module QasU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QaJ Qad QaD Qam QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qam.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qaz.
Import Qar Qbe.
Import Qb2 Qaw.

Import Qsl.
Import Qh6 QbL Qd4.
Import Qa3.
Import Qa2.
Import QhL.
Import Qdh Qam.
Import Qtk.
Definition beacon_reads {F}(s:state 64 F)bs tx msg:=
linked_code_cache s tx(block_key_address bs) /\read_indexes s bs tx /\linked_slot s msg 152 /\linked_slot s msg 160.
Definition undo_peer {F}(s:state 64 F)tx (old warm:list table_instance) r:=
List.In r old \/List.In r warm \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r).
Definition undo_read_cell {F}(s:state 64 F)bs tx msg old fresh warm a:=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/
exists r b len,List.In r((old++fresh)++warm) /\undo_peer s tx old warm r /\instance_segments r b len /\contained_word b len a.

Lemma undo_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm (blk:bool) spec item:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
(blk=false ->List.In(record_offset spec)[8;24;40;56]) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) Member Safe base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len.
split;[exact I|split;[|auto]].
destruct blk.
+ left;rewrite ListEq;apply in_elt.
+ right;right;exists(record_offset spec);exact(conj(Safe eq_refl)(proj2 Slot)).
Qed.
Theorem undo_message_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(undo_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(intros;cbn;tauto) ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(undo_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false (Build_record_table 8 20 24 32) a G (or_introl eq_refl) ltac:(intros;cbn;tauto) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(undo_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(discriminate) ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.


Lemma undo_message_slot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm off:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->List.In off [152;160] ->linked_slot s msg off ->
(forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->linked_slot t msg off.
Proof.
intros Lay Pt Grow D B Off L Keep.
pose proof Lay as(H & _ & _ & _ & _ & _ & MF & FH & _ & _ & _ & _ & W & Gr & _).
apply(linked_slot_keep s t msg off 176 hp stop L H Pt Grow D B);[destruct Off as[<-|[<-|[]]];lia|pose proof(w2n_lt hp);lia|intros a C;apply Keep;right;right;now left|].
intros r b len a S Tr Seg C.
assert(I:List.In r warm).
{ assert(Find:exists spec,List.In spec message_access_rows /\record_offset spec=off).
{ destruct Off as[<-|[<-|[]]];[exists(List.hd account_index_table message_access_rows)|exists(List.hd account_index_table(List.tl message_access_rows))];split;[left| |right;left|];reflexivity. }
destruct Find as(spec & In & E).
destruct(row_binding_member s msg _ _ spec W In)as(pre & q & post & Eq & (_ & Sq) & _).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
rewrite E in Sq.
assert(r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)(proj1(proj1 Gr q(in_or_app _ _ _(or_intror Iq)))));congruence).
now subst r. }
apply Keep;right;right;right;exists r,b,len;split;[apply in_or_app;now right|split;[right;now left|auto]].
Qed.

Theorem beacon_reads_keep {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->beacon_reads s bs tx msg ->
(forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->beacon_reads t bs tx msg.
Proof.
intros Lay P Grow D B (Cache & Idx & Aa & Ak) K.
destruct(undo_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay(proj1 Lay)P Grow Cache Idx D B K)as(C & I).
split;[exact C|split;[exact I|split]].
- exact(undo_message_slot s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 152 Lay P Grow D B (or_introl eq_refl) Aa K).
- exact(undo_message_slot s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 160 Lay P Grow D B (or_intror(or_introl eq_refl)) Ak K).
Qed.
End QasU.

Module QbRj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qam Qbe QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QaH Qaw.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QaET.
Import QasU QaGY Qv6 Qdh QoW Qbh.
Import SourceSemantics.
Import QN QY.
Local Opaque evaluate guest_table.
Definition replay_segments {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first old fresh warm b len:=
message_table_regions bs pl rows n bo arr tx log builder fence first b len \/
exists q,List.In q((old++fresh)++warm) /\undo_peer s tx old warm q /\instance_segments q b len.

Lemma replay_target_separation {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior inners tab:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first inners ->
(forall p,registered_storage_table prior p ->exists q,List.In q inners /\table_address q=p) ->
((exists off,List.In off [16;32;48;64] /\gas_cell s tx off=Word tab) \/registered_storage_table prior tab) ->
exists r,table_address r=tab /\reusable_instance_ready s hp r /\
apart_from(replay_segments s bs pl rows n bo arr tx log builder fence first old fresh warm)r.
Proof.
intros Lay Ext Cv [(off & Ioff & Slot)|Rg].
- destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq);subst off.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & ND & _).
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & Fresh & ((_ & Sl) & _)).
rewrite Slot in Sl;injection Sl as ->.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
exists item;split;[reflexivity|split;[exact(proj1(proj1 Gr item I))|]].
intros b len c k[Own|(q & J & Peer & Seg)] Hit;[exact(proj2(proj1 Gr item I)b len c k Own Hit)|].
refine(proj2 Gr item q I J _ b len c k Seg Hit).
pose proof ND as Nd;rewrite map_app in Nd;apply NoDup_app_remove_r in Nd;rewrite map_app in Nd;apply NoDup_app_remove_l in Nd.
assert(Ne:List.In q(old++pre++post++warm) ->table_address item<>table_address q).
{ assert(L:(old++fresh)++warm=(old++pre)++item::(post++warm))by(rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite L,map_app in ND;cbn[map]in ND.
intros In E;apply(List.NoDup_remove_2 (map table_address (old++pre))(map table_address(post++warm))(table_address item) ND).
rewrite <-map_app,E;apply in_map;rewrite <-app_assoc;exact In. }
destruct Peer as[O|[W|(i & Off & Same)]].
+ apply Ne;apply in_or_app;now left.
+ apply Ne;repeat (apply in_or_app;right);exact W.
+ intros SameAddr;apply(mutable_field_apart s tx fresh spec(table_address item)i Tx Nd Tin Mut Slot Off);now rewrite SameAddr.
- destruct(Cv tab Rg)as(r & I & Addr).
destruct(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inners r Ext I hp old fresh warm Lay)as(R & A).
exists r;split;[exact Addr|split;[exact R|]].
intros b len c k[Own|(q & J & _ & Seg)] Hit;apply(A b len c k);[left;exact Own|exact Hit|right;exists q;auto|exact Hit].
Qed.

Lemma replay_region {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
undo_read_cell s bs tx msg old fresh warm a ->
exists b len,replay_segments s bs pl rows n bo arr tx log builder fence first old fresh warm b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a.
Proof.
intros Lay D;pose proof Lay as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & _ & _ & _ & Gr & _ & Bounds).
destruct D as[B|[T|[M|(q & b & len & J & Peer & Seg & C)]]].
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
exists bs,80;destruct(Bounds _ _ O)as(L & K & U);exact(conj(or_introl O)(conj L(conj K(conj U B)))).
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
exists tx,72;destruct(Bounds _ _ O)as(L & K & U);exact(conj(or_introl O)(conj L(conj K(conj U T)))).
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
exists fence,(w2n first-w2n fence);destruct(Bounds _ _ O)as(L & K & U).
refine(conj(or_introl O)(conj L(conj K(conj U _))));unfold contained_word in *;lia.
- pose proof(proj1(proj1 Gr q J))as(L & W & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exists b,len;split;[right;exists q;auto|exact(conj Lb(conj Ln(conj Eb C)))].
Qed.
End QbRj.

Module QbDr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qam Qad QZ QY QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QaH.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QasU Qre QoW QsM Qjm QiL Qi4 Qia Qke.
Import SourceSemantics.
Import QN QQ QY QZ Qad.
Local Opaque evaluate guest_table.
Import Qac QbRj.
Import Qsl QhL QbWY.
Lemma beacon_reads_frame {F}(s t:state 64 F)bs tx msg:
state_frame t=state_frame s ->beacon_reads s bs tx msg ->beacon_reads t bs tx msg.
Proof.
intros Fr(C & I & A & K).
split;[exact(linked_cache_frame s t _ _ C (f_equal(@globals 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)(f_equal(@memory 64 F)Fr))|].
exact(conj(read_indexes_state_frame s t bs tx Fr I)(conj(beacon_link_frame s t msg 152 Fr A)(beacon_link_frame s t msg 160 Fr K))).
Qed.

Theorem beacon_replay_reads {F}(w en fin:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv:
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
mapped en ->beacon_reads w bs tx msg ->
((exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word tab) \/registered_storage_table prior tab) ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,has_word en(strlit "value")value /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
beacon_reads fin bs tx msg /\(forall i,i=152 \/i=160 ->gas_cell fin msg i=gas_cell w msg i).
Proof.
intros(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv) Frame M Reads Tr T K Run.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
unfold gas_cell in Tr;rewrite Mem in Tr.
destruct(replay_target_separation w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv Tr)as(r & Addr & Ready & Apart).
assert(Rs:reusable_instance_ready en hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame w en hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _) Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T.
assert(Keep:forall a,undo_read_cell w bs tx msg old fresh warm a ->memory fin a=memory w a).
{ intros a A;rewrite <-Mem.
destruct(replay_region w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)
as(b & len & R & Low & Sz & End & C).
destruct Run as[Del|(value & V & SetRun)].
- apply(runtime_delete_writes en fin r hp rv Rs(proj1 M)T Del).
intros(c & k & Hit & Cont);pose proof(Apart b len c k R Hit);unfold segment_apart,contained_word in *;lia.
- apply(separated_row_set_word en fin hp r key value rv a Rs Hen Lim M T K V SetRun).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(apart_as_segments _ r)Apart b len R)C)))). }
split.
- destruct Run as[Del|(value & V & SetRun)].
+ destruct(evaluate_invariants _ _ _ _ Del)as(D & _ & B & _).
assert(P:heap_ptr_at fin hp)by(unfold heap_ptr_at;rewrite(Qi4.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact Hen).
exact(beacon_reads_keep w fin bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay P (N.le_refl _) (eq_trans D Dom)(eq_trans B Byt) Reads Keep).
+ destruct(evaluate_invariants _ _ _ _ SetRun)as(D & _ & B & _).
destruct(setter_layout_globals en fin hp rv M Hen Al Lim SetRun)as(_ & top & P & _ & Span).
exact(beacon_reads_keep w fin bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay P (proj1 Span) (eq_trans D Dom)(eq_trans B Byt) Reads Keep).
- intros i J;unfold gas_cell;apply Keep;right;right;left;unfold contained_word;pose proof(w2n_lt hp);destruct J as[->| ->];rewrite frame_slot_offset by lia;lia.
Qed.
End QbDr.

Module QmL.
Import Qa5y QaGx QaY1 Qap.
Import QaeW.
Import QbpX.
Import QaP Qg4 Qi4.
Import Qc1 QbWZ QaQ.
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
Import QN QQ Qp5 Qas QT QaC5 Q5i Qlp QeH.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import QY QU Qac Qre QaEj QKR QoG QaE QwI Qahd Qaw QEf QCl QcM QkA QJ QiL QgU.
Import Qb2 QAt Qy5 Qar Qad QoW.
Import QaGY QcQE QcQF QcbC.
Import Qae Quz Qhw Qia Qi4 Qam QaQ QaW.
Definition epilogue_protected {F}(x y:state 64 F):=
(forall a,w2n heap_limit<=w2n a ->memory y a=memory x a) /\
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\memaddrs y=memaddrs x /\
(forall low,allocated_through low(globals x) ->allocated_through low(globals y)).

Lemma epilogue_frame {F}(s t:state 64 F):state_frame t=state_frame s ->epilogue_protected s t.
Proof.
intros Same;split.
- intros a _;exact(f_equal(fun z:state 64 F=>memory z a)Same).
- split;[intros k _;exact(f_equal(fun z:state 64 F=>FLOOKUP(globals z)k)Same)|].
split;[exact(f_equal(@memaddrs 64 F)Same)|].
now rewrite(f_equal(@globals 64 F)Same:globals t=globals s).
Qed.
Lemma epilogue_trans {F}(s t u:state 64 F):epilogue_protected s t ->epilogue_protected t u ->epilogue_protected s u.
Proof.
intros(A & B & Dom & Mono)(C & D & Dom2 & Mono2);split;[intros a L;rewrite(C a L);exact(A a L)|].
split;[intros k K;rewrite(D k K);exact(B k K)|].
split;[now rewrite Dom2|intros low P;exact(Mono2 low(Mono low P))].
Qed.
Import QasU QbDr.
Definition replay_extension {F}(x y:state 64 F)bs tx msg:=
beacon_reads x bs tx msg ->beacon_reads y bs tx msg /\
(forall i,i=152 \/i=160 ->gas_cell y msg i=gas_cell x msg i).
Lemma replay_frame {F}(x y:state 64 F)bs tx msg:
state_frame y=state_frame x ->replay_extension x y bs tx msg.
Proof.
intros Same R;split;[exact(beacon_reads_frame x y bs tx msg Same R)|].
intros i _;unfold gas_cell;now rewrite(f_equal (@memory _ _)Same:memory y=memory x).
Qed.
Lemma replay_trans {F}(x y z:state 64 F)bs tx msg:
replay_extension x y bs tx msg ->replay_extension y z bs tx msg ->replay_extension x z bs tx msg.
Proof.
intros A B R;destruct(A R)as(Ry & K);destruct(B Ry)as(Rz & L).
split;[exact Rz|intros i I;now rewrite(L i I),(K i I)].
Qed.
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Lemma beacon_state_frame (s t:state 64 F):state_frame t=state_frame s ->G s ->G t.
Proof.
intros Same (Pair & Order);split.
- eapply beacon_runtime_frame;[exact Same|exact Pair].
- exact(driver_orders_memory bs pl bo msg tx head s t (f_equal (@memory _ _) Same)Order).
Qed.


Definition undo_target (en:state 64 F) prior (tab key:word 64):Prop:=
exists hp r,heap_ptr_at en hp /\table_address r=tab /\truncate_row en hp r /\journal_key_region hp r key /\
((exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word tab) \/
(registered_storage_table prior tab /\table_bytes r=32 /\w2n packet+96<=w2n tab)).

Lemma selected_undo_target(w en:state 64 F) count prior tab key:
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
pointer_floor(w2n packet+96)prior ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->
w2n(count-n2w 1)%w<w2n count ->
gas_cell w(journal_slot log(count-n2w 1)%w)0=Word tab ->
gas_cell w(journal_slot log(count-n2w 1)%w)8=Word key ->
known_journal_table w tx address prior tab key ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
undo_target en prior tab key.
Proof.
intros (n0 & L & N & _ & (hp & outer & members & Reg & _ & Id & Dir & _ & Keys & Inner) & _ & _ & OH & _)
Floor Count Lt Tab Key Known Frame.
rewrite Count in N;injection N as <-.
destruct Dir as(_ & Slot & _ & _ & H & _ & _ & _ & (Ro & _ & Rows & _) & _).
assert(Mem:memory en=memory w)by exact(f_equal (@memory _ _) Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal (@memaddrs _ _) Frame).
assert(Be:be en=be w)by exact(f_equal (@be _ _) Frame).
assert(Hp:heap_ptr_at en hp).
{ unfold heap_ptr_at;rewrite(f_equal (@globals _ _) Frame:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact H. }
assert(Region:forall r,retained_journal_keys w log(w2n count)hp r ->table_address r=tab ->journal_key_region hp r key).
{ intros r R Eq;destruct(R _ Lt ltac:(now rewrite Eq))as(k & K & Gk);rewrite Key in K;injection K as <-;exact Gk. }
destruct Known as[(off & I & _ & Sl)|[Eq|Rg]].
- destruct(OH hp count H Count off I)as(r & Sr & Tr & _ & Hist).
assert(Er:table_address r=tab)by(rewrite Sl in Sr;now injection Sr).
exists hp,r;split;[exact Hp|split;[exact Er|split;[exact(truncate_row_data w en hp r Mem Dom Be Tr)|split;[exact(Region r Hist Er)|]]]].
left;exists off;split;[cbn in I|-*;tauto|unfold gas_cell;rewrite Mem;exact Sl].
- assert(Er:table_address outer=tab)by congruence.
exists hp,outer;split;[exact Hp|split;[exact Er|split;[exact(truncate_row_data w en hp outer Mem Dom Be Ro)|split;[exact(Region outer Keys Er)|]]]].
left;exists 32;split;[cbn;auto|unfold gas_cell;rewrite Mem,<-Er;exact(proj2 Slot)].
- destruct(proj2(Reg tab)Rg)as(r & Ir & Er & Width).
exists hp,r;split;[exact Hp|split;[exact Er|split;[exact(truncate_row_data w en hp r Mem Dom Be(proj1(Rows r Ir)))|split;[exact(Region r(proj2(Inner r Ir))Er)|]]]].
right;exact(conj Rg(conj Width(Floor tab Rg))).
Qed.

 
Theorem beacon_restore_step(x ep:state 64 F):
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(QgU.epilogue_call,x)=(None,ep) ->(G ep /\preserves_reservations x ep bs tx msg fence first) /\epilogue_protected x ep /\replay_extension x ep bs tx msg /\reserved_undo_words x ep bs tx msg fence first log /\group_pass x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord Run.
destruct(epilogue_exit x ep (proj1 M)Run)as[Fr|(e & last & sw & Fe & Snap & ArgSnap & W & Stop & Fl)].
- exact(conj(conj(beacon_state_frame x ep Fr Gx)(preserve_reservations_frame x ep bs tx msg fence first Fr))(conj(epilogue_frame x ep Fr)(conj(replay_frame x ep bs tx msg Fr)(conj(undo_words_same x ep bs tx msg fence first log Fr)(pass_frame x ep log Fr))))).
- enough(End:(G last /\preserves_reservations x last bs tx msg fence first) /\epilogue_protected x last /\replay_extension x last bs tx msg /\reserved_undo_words x last bs tx msg fence first log /\group_pass x last log).
{ destruct End as((Gt & Pres) & Prot & R & Words & Pass).
exact(conj(conj(beacon_state_frame last ep Fl Gt)(preserve_reservations_trans x last ep bs tx msg fence first Pres(preserve_reservations_frame last ep bs tx msg fence first Fl)))(conj(epilogue_trans x last ep Prot(epilogue_frame last ep Fl))
(conj(replay_trans x last ep bs tx msg R(replay_frame last ep bs tx msg Fl))(conj(undo_words_frame x last ep bs tx msg fence first log Fl Words)(pass_end x last ep log Fl Pass))))). }
pose proof(beacon_state_frame x e Fe Gx)as Ge.
assert(Me:mapped e)by(change(mapped(state_frame e));rewrite Fe;exact M).
destruct(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x e Fe Lx)
as(prior & (rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) & Floor).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last /\(G last /\preserves_reservations x last bs tx msg fence first) /\epilogue_protected x last /\replay_extension x last bs tx msg /\reserved_undo_words x last bs tx msg fence first log /\group_pass x last log)by exact(proj2 Post).
pose proof(epilogue_frame x e Fe)as Pe.
pose proof(replay_frame x e bs tx msg Fe)as Re.
pose proof(preserve_reservations_frame x e bs tx msg fence first Fe)as PeR.
pose proof(undo_words_same x e bs tx msg fence first log Fe)as BaseWords.
pose proof(pass_frame x e log Fe)as BasePass.
clear Stop Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[auto 8|].
destruct IH as(Mw & (Gw & Pres) & Pw & Rw & KeepW & PassW).
pose proof(restore_head_live_p e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me ltac:(lia) Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & _).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(byte_flow_sound journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(mapped_preserved _ _ _ _ B Mw)|].
destruct(journal_guard_live w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(restore_physical_table_update(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite FrEn;exact Mw).
assert(Gen:G en).
{ eapply beacon_state_frame;[exact FrEn|].
eapply beacon_heap_transfer;[exact Mw|reflexivity|reflexivity| | |intros;reflexivity|].
- intros k InK;unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact Gw. }
pose proof(selected_undo_target w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
split.
2:{ split.
2:{ split.
2:{ split.
2:{ apply(pass_end x fin u log FrU).
intros b len extra Lo Sz FitB Gr.
destruct(PassW b len extra Lo Sz FitB Gr)as(GrW & Keep).
destruct Target as(h & rr & Hh & Addr & Row & Zone & _).
pose proof(proj1(proj1 Gx))as(h0 & os & fs & ws & P0 & _ & Lim0 & _).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj P0(conj(N.le_refl _)Lim0))))as(hw & Hw & Lhw & _).
assert(Hen:heap_ptr_at en hw).
{ unfold heap_ptr_at;rewrite(f_equal (@globals _ _) FrEn:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Hw. }
assert(hw=h)by(unfold heap_ptr_at in Hen,Hh;rewrite Hh in Hen;now injection Hen);subst hw.
pose proof(proj1(proj1 Gen))as(h1 & os1 & fs1 & ws1 & P1 & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(h1=h)by(unfold heap_ptr_at in P1,Hh;rewrite Hh in P1;now injection P1);subst h1.
destruct(journal_group_step w en fin log b len extra tab count h rr key rv GrW Lo Sz
ltac:(pose proof(FitB h0 P0);lia) Low ltac:(lia) Count CapW Lt Tab FrEn Men Hh Addr Row Zone T K
ltac:(destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right];
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]))
as(GrF & Wf).
split;[exact GrF|intros a A;rewrite(Wf a A);exact(Keep a A)]. }
apply(undo_words_frame x fin u bs tx msg fence first log FrU).
intros owns Rx b len Ob Clear a A.
pose proof(preserve_reservations_count w en bs tx msg fence first count FrEn owns(Pres owns Rx))as Ren.
rewrite <-(KeepW owns Rx b len Ob Clear a A).
rewrite <-(f_equal(@memory 64 F)FrEn:memory en=memory w).
destruct Target as(h & rr & Hh & Addr & Row & Zone & Which).
refine(undo_region en fin bs tx msg fence first owns b len tab key rv h rr Ren Ob Men Hh Addr Row _ T K _ a A).
- destruct Which as[Slot|(Registered & Width & High)];[now left|].
destruct(classic(exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word tab))as[Yes|No];[now left|right].
exact(Clear e w en sw count h rr wv Fe Snap ArgSnap Wi Guard Nz Count FrEn ltac:(now rewrite Addr) Hh Row Width ltac:(now rewrite Addr)).
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]. }
refine(replay_trans x fin u bs tx msg _ (replay_frame fin u bs tx msg FrU)).
apply(replay_trans x w fin bs tx msg Rw);intro R.
refine(beacon_replay_reads w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men R _ T K _).
- destruct Target as(h & rr & Hh & Addr & Row & Zone & [Slot|(Registered & _)]).
+ now left.
+ now right.
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]. }
refine(epilogue_trans x fin u _ (epilogue_frame fin u FrU)).
apply(epilogue_trans x en fin).
- apply(epilogue_trans x w en Pw).
refine(epilogue_trans w (set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) en _ (epilogue_frame _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low (p & P & Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact P. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h & rr & Hh & Addr & Row & _).
pose proof(proj1(proj1 Gen))as(h0 & os & fs & ws & P0 & _ & Lim & _).
assert(h=h0)by(unfold heap_ptr_at in Hh,P0;rewrite Hh in P0;now injection P0);subst h0.
rewrite <-Addr in T.
split;[|split].
3:{ destruct Branch as[(At & Eval)|(At & Eval & Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low (p & P & Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;auto)(proj1 Men) Eval);exact P.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(setter_keeps_frontier low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ intros a A;apply(runtime_delete_writes en fin rr h rv (proj1 Row)(proj1 Men)T Eval).
intros(c & len & Seg & C);pose proof(row_segments_below en h rr c len Row Seg);unfold contained_word in C;lia.
+ assert(V:has_word en(strlit "value")old).
{ unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0. }
exact(reusable_set_high en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Men) Eval).
+ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Men) Eval). }
enough(End:G fin /\preserves_reservations en fin bs tx msg fence first).
{ split;[exact(beacon_state_frame fin u FrU(proj1 End))|].
apply(preserve_reservations_trans x w u bs tx msg fence first Pres).
apply(preserve_reservations_trans w en u bs tx msg fence first(preserve_reservations_count w en bs tx msg fence first count FrEn)).
exact(preserve_reservations_trans en fin u bs tx msg fence first(proj2 End)(preserve_reservations_frame fin u bs tx msg fence first FrU)). }
pose proof(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as RtEn.
destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ destruct Target as(h & r0 & Hp & Addr & Row & _ & [(off & Ioff & Slot)|(Reg & Width & High)]).
* destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq).
split.
exact(beacon_tx_delete head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row)))) T Eval).
exact(delete_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row)))) T Eval).
* exact(beacon_inner_delete head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab rv Men Gen LiveW FrEn Reg ltac:(lia) T Eval).
+ assert(V:has_word en(strlit "value")old).
{ unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0. }
pose proof Target as(h & r0 & Hp & Addr & Row & Zone & [TxSlot|(Reg & Width & High)]).
* destruct TxSlot as(off & Ioff & Slot).
destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq).
split.
exact(beacon_tx_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key old rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone))))) T K V Eval).
exact(set_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec tab key old rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone))))) T K V Eval).
* exact(beacon_inner_set head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab key old rv Men Gen LiveW FrEn Reg ltac:(lia) T K V Eval).
Qed.
End Restore.
End QmL.

Module Qb3p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qa3 QY QT QU QZ Qlz QQ QbL Qia Qi4 QaH QaQ QN Qam Qar QaJ Qad Qgo Qbe QaS Qd4 Qb2 Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem payment_runtime_delete {F}(s t:state 64 F)bs tx msg fence first (extra:word 64->N->Prop) row tab ret:
runtime_tables_owning s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->caller_table_links s ->
List.In row tx_rows ->gas_cell s tx(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
caller_table_links t.
Proof.
intros (hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Links Member Slot M T Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Group:reusable_instance_group s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
destruct(Fields row Member)as(hr & item & Hi & Si & Live).
unfold heap_ptr_at in Hi;rewrite H in Hi;injection Hi as <-.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
assert(InItem:List.In item(old++fresh)).
{ destruct(row_binding_member s tx _ _ row Tx Member)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 Live)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
now subst q. }
pose proof(runtime_delete_writes s t item hp ret (proj1 Live)(proj1 M) Arg Run)as Keep.
assert(W:forall b len x,extra b len ->contained_word b len x ->memory t x=memory s x).
{ intros b len x O C;apply Keep;intros(addr & size & Target & CellIn).
pose proof(proj2(proj1 Group item InItem)b len addr size O Target)as D.
unfold segment_apart in D;unfold contained_word in *;lia. }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(fun k I=>delete_global_read s t k ret I (proj1 M) Run)as Gl.
assert(P:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl by(cbn;auto);exact H).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;auto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;auto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
assert(Next:forall r,List.In r(old++fresh) ->truncate_row s hp r ->
exists q,table_address q=table_address r /\table_bytes q=table_bytes r /\truncate_row t hp q).
{ intros r I Tr;exists r;split;[reflexivity|split;[reflexivity|]].
destruct(classic(table_address r=table_address item))as[Eq|Ne].
- assert(E:r=item)by(exact(reusable_address_unique s hp hp r item (proj1 Tr)(proj1 Live)Eq)).
subst r;destruct(linked_member_delete s t hp item ret (proj1 Live)(proj2 Live)(proj1 M) Arg Run)as(Deleted & New).
destruct(proj1 Live)as(Base & Width & Wide & _);exact(conj(conj Base(conj Width(conj Wide Deleted)))New).
- apply(truncate_row_segments s t hp r Tr Dom Byte).
intros b len x Seg C;apply Keep;intros(addr & size & Target & CellIn).
pose proof(proj2 Group item r InItem I (not_eq_sym Ne)b len addr size Seg Target)as D.
unfold segment_apart in D;unfold contained_word in *;lia. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as <-;rewrite Tt in Tg;injection Tg as <-.
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(proj2 Tframe);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z & A & _ & Z).
exists hp,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold gas_cell in *;rewrite(proj2 Tframe);[exact Sr|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block Bin)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(reusable_address_unique s hp hp br q(proj1 Rb)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(gas_cell s bs 72=Word(table_address q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z & A & Wz & Z).
exists hp,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D & WordS);split;[now rewrite Dom|].
unfold gas_cell in *;rewrite(proj2 Bframe);[exact WordS|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb3p.

Module QI7.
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
Import QNj Qcm QpW.
Import QaW QJf ProtectedGlobal QUw Qwd Q8A Q0x Qwc Qag Qdl QvW.
Import Q6K QPx QbK7 QAJ Qary.
Import QsQ Qq3 Qadl Q1A Qdf Qat QaU Qau Ql5.
Definition creation_install_tail:=match create_deposit_tail with DecCall _ _ _ _ (Seq _ (Seq _ q))=>q|_=>panLang.Skip end.
End QI7.

Module QafM.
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
Import QI7 QapI.
Theorem creation_install_avoids_evm {F}:@avoids_evm_error F creation_install_tail.
Proof. apply(caught_error_free_sound _ (@safe_caught_callee_sound F 24));vm_compute;reflexivity. Qed.
End QafM.

Module QJj.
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
Lemma catches_evm_error {F} f args key h:
@avoids_evm_error F h ->@avoids_evm_error F (panLang.Call(Some(None,Some(strlit "EvmErr",(key,h)))) f args).
Proof.
intros Safe s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _) in E;discriminate E.
- destruct(bool_decide(tag=strlit "EvmErr")) eqn:Tag in E.
+ destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exact(Safe (set_var key exn (set_locals(locals s)z)) _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E).
+ injection E as Z _ _;subst tag;discriminate Tag.
Qed.
Definition create_exception_handler:=match creation_deposit_handler with
|Dec _ _ _ (panLang.Call (Some(_,Some(_,(_,h)))) _ _)=>h|_=>panLang.Skip end.
Example create_handler_shape:creation_deposit_handler=Dec(strlit "err")One(Const(n2w 0))
(panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err",create_exception_handler))))(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]).
Proof. reflexivity. Qed.
Example create_handler_safe:evm_error_free(evm_safe_callee 16)create_exception_handler=true /\
evm_error_free(evm_safe_callee 16)failed_create_restore=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem creation_prefix_avoids_evm {F}:@avoids_evm_error F creation_finish_prefix.
Proof.
destruct failed_prefix_shape as(Outer & Snap & Cond);rewrite Outer;apply avoids_branch.
- rewrite Snap;apply avoids_dec;rewrite Cond;apply avoids_branch.
+ rewrite create_handler_shape;apply avoids_dec,catches_evm_error.
exact(evm_error_free_sound _ (@evm_safe_callee_sound F 16) _ (proj1 create_handler_safe)).
+ exact(evm_error_free_sound _ (@evm_safe_callee_sound F 16) _ (proj2 create_handler_safe)).
- exact(evm_error_free_sound _ (@evm_safe_callee_sound F 16) panLang.Skip eq_refl).
Qed.
End QJj.

Module QzQ.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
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
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qrj.
Import Qaw Qbn.
Import Qco.
Import QkN Qjm QuG Qia QaH Qbh Qeh Qb5 Qg0 Qn8 ProtectedGlobal Qah.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=guest_table ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(run_keeps_key k delete_family Closed (_,s) C Body _ _ E).
Qed.
Import QL5 QwG QJc Qcg Qlz Qb2.
Import Qaq QbL Qgh QaAc QbE.
Import QaIH QaQ Qrt QwI QoW Q5y QtD QaJ.
Import QqB Qxp Qwe QAj QatP.
Lemma rebase_child_rows_to_runtime {F}(s:state 64 F)bs tx hp msg fence first owns child floor a b:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
child_access_rows s hp child a b.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Ptr C Ac St.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa & Pb & Wa & Wb & Ra & Rb & _);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold gas_cell in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with table_address a=table_address ?x=>set(account:=x) in * end.
lazymatch type of Pb with table_address b=table_address ?x=>set(storage:=x) in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).

assert(Aeq:a=account)by(exact(reusable_address_unique s floor hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(reusable_address_unique s floor hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).

destruct C as(P1 & P2 & W1 & W2 & L1 & L2 & Apart).
refine(conj P1(conj P2(conj W1(conj W2(conj _ (conj _ Apart)))))).
- split;[rewrite Aeq;exact(proj1(proj1 Group account Ia))|exact(proj2 L1)].
- split;[rewrite Beq;exact(proj1(proj1 Group storage Ib))|exact(proj2 L2)].
Qed.


Import QAw QaBX QiL QaE Qazx QawW QtD.
End QzQ.

Module Q2d.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaq QZ QzQ Qbh QpR QaQ Qgh QqB QbE Qad Qae.
Open Scope N_scope.
Definition live_child_table_layout {F}(s:state 64 F) child:Prop:=exists bs tx msg fence first owns,
runtime_tables_owning s bs tx msg fence first owns /\load_table(memory s)child 168=load_table(memory s)msg 152 /\load_table(memory s)child 176=load_table(memory s)msg 160.
End Q2d.

Module QaiT.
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
Import extra.
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
Import alignment.
Import Qbk Q2d QcS.

Import Qci QiO.
Definition deposit_address {F}(s en:state 64 F)(hp:word 64):=exists msg key,
has_word s(strlit "msg")msg /\has_word en(strlit "addr")key /\
(w2n(msg+n2w 32)%w+8<=w2n hp ->gas_cell s msg 32=Word key).

Theorem placed_code_install_high {F}(s t:state 64 F)hp n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "n")n ->w2n n<=65536 ->
evaluate(creation_install_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached creation_install_tail s(function_body guestFn_set_code)en /\
has_word en(strlit "code")hp /\has_word en(strlit "code_len")n /\
w2n hp+w2n n<=w2n heap_limit /\
table_heap_frame s en hp (heap_next hp (n+n2w 8)%w) /\
FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals en)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") /\
evaluate(function_body guestFn_set_code,en)=(Some(panSem.Return value),fin) /\
Qac.state_frame t=Qac.state_frame fin /\deposit_address s en hp /\
(forall addr,w2n heap_limit<=w2n addr ->memory en addr=memory s addr).
Proof.
intros M Hp Fit Narg Small Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & AlAt & Al & At & Tail & ->).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Narg in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?st)=_=>destruct(heap_alloc_return st z (n+n2w 8)%w val (proj1 M) ltac:(unfold has_word;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity) Al)as(p & Ptr & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Range:w2n hp+w2n n<=w2n heap_limit).
{ specialize(Grow Fit);rewrite frame_slot_offset in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(c:=st)in Tail,At end.
change(evaluate(Seq(Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(Const(n2w 0)))),c)=(Some(panSem.Return ret),last))in Tail.
lazymatch type of Tail with evaluate(Seq ?q _,_)=_=>destruct(seq_return_after q _ _ _ _ (frame_statement_exit q eq_refl) Tail)as(u & Copy & Next)end.
lazymatch type of Next with evaluate(Seq ?q _,_)=_=>destruct(seq_return_after q _ _ _ _ (frame_statement_exit q eq_refl) Next)as(v & SetCall & End)end.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Copy))as SetSeq.
pose proof(reached_child _ _ _ _ _ _ SetSeq(seq_left_run _ _ _))as CallAt.
destruct(returning_local_call c u None _ _ Copy)as(bd & lc & sc & rv & copied & (vs & A & L & _) & Eval & Frame & Names).
assert(CodeAt:code c=guest_table)by exact(path_code _ _ (proj1 M)_ _ At).
assert(Dst:has_word c(strlit "stored_code")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "n")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Narg).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c)(strlit "code"))as[src|]in A;[injection A as <-|discriminate A].
assert(Fc:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(copied_range st copied hp (w2n n) rv eq_refl ltac:(rewrite n2w_w2n;reflexivity) ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt heap_limit);lia) Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _).
destruct(returning_local_call u v None _ _ SetCall)as(bd & env & sh & value & fin & Ent & Body & Last & _).
pose proof(reached_child _ _ _ _ _ _ CallAt(called_run _ _ _ _ _ _ _ Ent))as Visit.
destruct Ent as(vs & A & L & Tick).
change(locals u=locals c)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u (panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(scalar_load_word u _ _ Read)as(key & ->).
destruct(frame_operand_cell u (strlit "msg") 32 key Read)as(msg & Message & Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as <-.
assert(Fs:FLOOKUP guest_table(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(function_body guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M)_ _ CallAt),Fs in L;destruct(_&&_)%bool in L;[injection L as <- <- <-|discriminate L].
assert(Gu:globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp (n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal (@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(memcpy_globals st copied _ CodeAt Eval)end;exact G. }
assert(OutsideCopy:forall cell,w2n cell+8<=w2n hp \/ scratchStart<=w2n cell ->memory u cell=memory s cell).
{ intros cell Bound;assert(Eq:memory u cell=memory copied cell)by exact(f_equal(fun x:state 64 F=>memory x cell)Frame);rewrite Eq.
transitivity(memory c cell);[apply Outside;destruct Bound;[left;lia|right;change(w2n heap_limit)with scratchStart in Range;lia]|exact(f_equal(fun m=>m cell)Mem)]. }
assert(Heap:table_heap_frame s u hp (heap_next hp (n+n2w 8)%w)).
{ constructor.
- exact Hp.
- unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- specialize(Grow Fit);lia.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- transitivity(memaddrs c);[exact Du|exact Dz].
- transitivity(be c);[exact Bu|exact Bz].
- intros;apply OutsideCopy;auto. }
pose proof(return_zero_state _ _ _ End)as ->.
eexists;exists fin,value;refine(conj Visit(conj eq_refl(conj eq_refl(conj Range(conj _(conj _ (conj _ (conj Body (conj Last (conj _ _)))))))))).
- eapply(table_heap_frame_exit s u);[reflexivity|exact Heap].
- change(FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(globals u)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts"));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- exists msg,key;split;[|split;[reflexivity|]].
+ unfold has_word in Message|-*;rewrite Names in Message;unfold c in Message;cbn [set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+ intro Bound;unfold gas_cell in *;rewrite <-Cell;symmetry;apply OutsideCopy;auto.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.

Theorem placed_code_install {F}(s t:state 64 F)hp n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "n")n ->w2n n<=65536 ->
evaluate(creation_install_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached creation_install_tail s(function_body guestFn_set_code)en /\
has_word en(strlit "code")hp /\has_word en(strlit "code_len")n /\
w2n hp+w2n n<=w2n heap_limit /\
table_heap_frame s en hp (heap_next hp (n+n2w 8)%w) /\
FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals en)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") /\
evaluate(function_body guestFn_set_code,en)=(Some(panSem.Return value),fin) /\
Qac.state_frame t=Qac.state_frame fin /\deposit_address s en hp.
Proof.
intros M HP Max Narg Small Run.
destruct(placed_code_install_high s t hp n ret M HP Max Narg Small Run)
as(en & fin & v & At & Code & Len & Range & Heap & A & I & E & Last & Addr & _).
exists en,fin,v;auto 12.
Qed.
End QaiT.

Module Qq7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qa3 QY Qh6 QZ QbL Qbh QaQ Qam Qar QaJ Qad Qgo Qbe QaS Qd4 Qb2 Qdp.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem payment_links_from_index {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes low:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
w2n hp<=w2n stop ->(w2n fence<=w2n packet \/ (w2n bs+80<=w2n packet /\w2n packet+bytes<=w2n tx)) ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
low<=w2n bs+72 ->(low=0 \/owns(n2w 88)(w2n bs+80-88)) ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Grow After Own BG TG Dom Byte Bound Prefix Write Links b u B U.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
rewrite BG,Bs in B;injection B as <-;rewrite TG,Ts in U;injection U as <-.
destruct(Links bs tx Bs Ts)as(Order & Fields & hb & q & Pb & Sb & Rb & Wb).
assert(Row:forall base spec r,
(base=tx /\List.In spec tx_rows \/base=bs /\spec=account_index_table) ->
gas_cell s base(record_offset spec)=Word(table_address r) ->truncate_row s hp r ->
truncate_row t stop r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item((old++fresh)++warm) /\
gas_cell s base(record_offset spec)=Word(table_address item)).
{ destruct Kind as[[-> I]|[-> ->]].
- destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item & I & Cell).
destruct(proj1 Gr item I)as(Ready & Apart).
assert(Eq:item=r)by(apply(reusable_address_unique s hp hp item r Ready(proj1 Tr));congruence).
subst item;apply(widen_truncate_row t hp stop r Grow);apply(truncate_row_segments s t hp r Tr Dom Byte).
intros x len a Seg [Low End];destruct Ready as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide x len Seg)as(Lo & _ & Upper).
assert(Below:low<=w2n x).
{ destruct Prefix as[->|Guard];[lia|].
pose proof(Apart _ _ _ _ Guard Seg)as Away;unfold segment_apart in Away.
change(w2n(n2w 88:word 64))with 88 in Away;lia. }
apply Write;[lia|lia|destruct Own as[O| ->];[|left;lia]].
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->
gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);[lia|lia|destruct After as[Late|Early];[left|right];lia]. }
split;[exact(transaction_field_floor_frame s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite Ptr in Pr;injection Pr as <-.
exists stop,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r (or_introl(conj eq_refl I))Sr Tr)]].
- unfold heap_ptr_at in Pb;rewrite Ptr in Pb;injection Pb as <-.
exists stop,q;split;[exact Stop|split].
+ destruct Sb as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Write;[exact Val| | |]];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);[lia|lia|left;lia].
+ exact(conj(Row bs account_index_table q (or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb) Wb).
Qed.

Theorem payment_links_window {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes low:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
w2n hp<=w2n stop ->(w2n fence<=w2n packet \/ (w2n bs+80<=w2n packet /\w2n packet+bytes<=w2n tx)) ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
low<=w2n bs ->(low=0 \/owns(n2w 88)(w2n bs+80-88)) ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group H T Grow Room Guard B G Dom Byte Low.
exact(payment_links_from_index s t bs tx msg fence first hp stop owns packet bytes low
Group H T Grow Room Guard B G Dom Byte (N.le_trans _ _ _ Low (N.le_add_r _ _))).
Qed.

Theorem payment_links_interval {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
w2n hp<=w2n stop ->w2n fence<=w2n packet ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group H T Grow Room Guard B G Dom Byte Keep.
exact(payment_links_window s t bs tx msg fence first hp stop owns packet bytes 0
Group H T Grow (or_introl Room) Guard B G Dom Byte (N.le_0_l _) (or_introl eq_refl) (fun a _=>Keep a)).
Qed.

Theorem payment_links_packet {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
w2n hp<=w2n stop ->w2n msg+176<=w2n packet ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group H T Grow Room.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Low & _).
exact(payment_links_interval s t bs tx msg fence first hp stop owns packet bytes Group H T Grow ltac:(lia)).
Qed.
End Qq7.

Module Qwm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qit QT QU QafM QbC QQ QI7 QaiT QJ Qq7 Qdw Qhg QaQ Qad Qbk QkR Qdp Qae.
Open Scope N_scope.

Lemma payment_runtime_frame {F}(s t:state 64 F)bs tx msg fence first owns h top:
runtime_tables_owning s bs tx msg fence first owns ->table_heap_frame s t h top ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group [H T A S B G Dom Byte Keep].
pose proof Group as(h0 & os & fs & ws & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)H)as E;injection E as ->.
exact(payment_links_packet s t bs tx msg fence first h top owns h 0 Group H T
(proj1 S) ltac:(lia) (or_intror eq_refl) B G Dom Byte (fun a Bound _=>Keep a Bound)).
Qed.

Theorem payment_install_links {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns (watch:word 64->Prop)n r:
let reg:=fun st=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first owns packet bytes in
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->has_word s(strlit "n")n ->w2n n<=65536 ->
(forall en fin hp ret,reached creation_install_tail s(function_body guestFn_set_code)en ->
has_word en(strlit "code")hp ->has_word en(strlit "code_len")n ->
w2n hp+w2n n<=w2n heap_limit ->heap_ptr_at s hp ->deposit_address s en hp ->reg en ->
evaluate(function_body guestFn_set_code,en)=(Some(panSem.Return ret),fin) ->
caller_table_links en ->reg fin /\caller_table_links fin /\forall a,watch a ->memory fin a=memory en a) ->
evaluate(creation_install_tail,s)=(r,t) ->launch_flow r ->reg s ->caller_table_links s ->
reg t /\caller_table_links t /\forall a,watch a ->memory t a=memory s a.
Proof.
intros reg M Owned Room Before Narg Small SetCode Run Flow Init Links.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(creation_install_avoids_evm s t err(proj1 M)Run). }
2:{ exfalso;refine(deccall_no_fall _ _ _ _ _ s t _ Run);reflexivity. }
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
destruct(placed_code_install s t hp n ret M Ptr Max Narg Small Run)as(en & fin & v & At & Code & Len & Range & Heap & A & I & Exec & Last & Addr).
destruct(SetCode en fin hp v At Code Len Range Ptr Addr
(registered_table_heap_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Init Owned Room Heap A I)Exec (payment_runtime_frame s en bs tx msg fence first owns _ _ (proj1 Init) Heap Links))as(Rt & L & W).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Rt)|].
split;[exact(caller_table_links_frame fin t Last L)|].
intros a K;rewrite(f_equal(fun x=>memory x a)Last:memory t a=memory fin a),(W a K).
apply(table_older_words _ _ _ _ Heap);pose proof(Fits packet bytes Owned);pose proof(Before a K);lia.
Qed.
End Qwm.

Module QbHI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qa3 QY Qh6 QZ Qa2 QbL QaH QaQ QN Qam Qar QaJ Qad Qgo Qbe QaS Qd4 Qb2 Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

 
Definition payment_peer_words {F}(s t:state 64 F)bs tx (extra:word 64->N->Prop):=
forall hp old fresh,heap_ptr_at s hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
reusable_instance_group s hp extra(old++fresh) ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop /\
forall b len x,other_segments extra (old++fresh) b len ->contained_word b len x ->memory t x=memory s x.

Theorem payment_peer_links {F}(s t:state 64 F)bs tx msg fence first (extra:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->caller_table_links s ->
runtime_tables_owning t bs tx msg fence first extra ->
memaddrs t=memaddrs s ->be t=be s ->payment_peer_words s t bs tx extra ->caller_table_links t.
Proof.
intros (hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Links
(h2 & o2 & f2 & w2 & _ & _ & _ & _ & _ & _ & _ & _ & Bt & Tt & _) Dom Byte Frame.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Group:reusable_instance_group s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
destruct(Frame hp old fresh H Block Tx Group)as(stop & P & Span & Keep).
assert(W:forall b len x,extra b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

assert(Next:forall r,List.In r(old++fresh) ->truncate_row s hp r ->
exists q,table_address q=table_address r /\table_bytes q=table_bytes r /\truncate_row t stop q).
{ intros r I Tr;exists r;split;[reflexivity|split;[reflexivity|]].
apply(widen_truncate_row t hp stop r Span);apply(truncate_row_segments s t hp r Tr Dom Byte).
intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj I Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as <-;rewrite Tt in Tg;injection Tg as <-.
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(proj2 Tframe);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z & A & _ & Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold gas_cell in *;rewrite(proj2 Tframe);[exact Sr|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block Bin)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(reusable_address_unique s hp hp br q(proj1 Rb)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(gas_cell s bs 72=Word(table_address q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z & A & Wz & Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D & WordS);split;[now rewrite Dom|].
unfold gas_cell in *;rewrite(proj2 Bframe);[exact WordS|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbHI.

Module QbMi.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qaw QT QU Qv6 QQ QbHI QHq Qia QkB Qg7 Qi4 QaH Qqy QaQ QN Qam Qar Qg4 Qad QaX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation insert:=(function_body guestFn_htab_set).
Local Abbreviation del:=(function_body guestFn_htab_del).

Local Lemma ready_payment_range {F}(s:state 64 F)hp r c k:
reusable_instance_ready s hp r ->instance_segments r c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(ready_segments_below s hp r c k Row Seg)as B.
destruct Row as(Base & _ & Wide & (Min & _ & _ & _ & End & pos & next & live & slots & Lay & _)).
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold instance_segments,array_segments,table_segment in Seg;unfold sourceBase in Base;
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity,Qar.table_stride in *;nia.
Qed.

Definition payment_inner_operand {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first (body:prog 64):=
exists items r,inner_extended s bs pl rows n bo arr tx log builder msg fence first items /\
List.In r items /\has_word s(strlit "t")(table_address r) /\
(body=insert ->exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value).

Theorem payment_peer_write {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first body ret:
let extra:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_tables_owning s bs tx msg fence first extra ->mapped s ->
(body=insert \/body=del) ->payment_inner_operand s bs pl rows n bo arr tx log builder msg fence first body ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->payment_peer_words s t bs tx extra.
Proof.
intros extra (h & os & fs & ws & Lay) M Kind (items & r & Ext & InR & T & Args) Run hp old fresh Hp Block Tx Rows.
pose proof Lay as(H & Al & Lim & _ & _ & _ & _ & _ & _ & _ & Bo & To & _ & Group & _ & Range).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Ob:old=os).
{ apply(bound_reusable_rows_unique s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(bound_reusable_rows_unique s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
destruct(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first items r Ext InR hp old fresh ws Lay)as(Ready & Sep).
assert(Apart:apart_from(other_segments extra(old++fresh))r).
{ intros b len c k Own Seg;apply(Sep b len c k);[|exact Seg].
destruct Own as[O|(q & Q & I)];[now left|right;exists q;split;[apply in_or_app;now left|exact I]]. }
destruct Kind as[->| ->].
- destruct(Args eq_refl)as(key & value & K & V).
destruct(setter_keeps_frontier (w2n hp)s t _ M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Lim)))Run Logic.I)
as(stop & P & Span & Max).
exists stop;split;[exact P|split;[exact Span|]].
intros b len x O C.
assert(Fit:88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct O as[Own|(q & Q & Seg)];[exact(Range b len Own)|].
exact(ready_payment_range s hp q b len (proj1(proj1 Rows q Q)) Seg). }
destruct Fit as(Low & Width & Bound).
exact(reusable_set_segment s t hp r key value ret Ready Hp Lim M T K V Run b len x Low Width Bound
(proj1(apart_as_segments _ r)Apart b len O) C).
- exists hp;split.
+ unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr") ret ltac:(cbn;auto) (proj1 M) Run);exact Hp.
+ split;[lia|]. intros b len x O C;apply(runtime_delete_writes s t r hp ret Ready (proj1 M) T Run).
intros(addr & size & Target & CellIn).
pose proof(Apart b len addr size O Target)as D.
unfold segment_apart in D;unfold contained_word in *;lia.
Qed.
End QbMi.

Module Qa2W.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qtw QhT QiJ QfI QT Qah QU Qde Qva QAp QlT QQ Qcaf Qoy QxY QOH Qafg Qjm QkB QAU Q81 Qbh QaH Qam Qar Qke Qad QaX Qb2 Qae.
Open Scope N_scope.
Import finite_map.
Import panLang.


 
Definition read_query hp r key:Prop:=
(w2n heap_limit<=w2n key /\w2n key+table_bytes r<=dimword 64) \/resident_read_key hp r key.

Lemma read_query_phase {F}phase(s:state 64 F)hp r key:
truncate_row s hp r ->aligned 3 hp ->heap_read_key phase s hp r key ->read_query hp r key.
Proof.
intros Row Al Key;right.
assert(Rel:first_read_key hp r key ->resident_read_key hp r key).
{ intro R;pose proof Row as((_ & _ & _ & _ & _ & _ & _ & End & pos & _ & _ & _ & Lay & _) & _).
exact(proj2(relative_key_query s (table_address r) hp _ _ _ pos _ key _ _ Lay End Al R)). }
destruct phase;[exact(Rel Key)|].
destruct Key as[R|(_ & Res)];[exact(Rel R)|exact Res].
Qed.

Theorem read_result {F}(s t:state 64 F)hp r key value ret:
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
read_query hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order).
Proof.
intros R H A B [(Hi & Fit)|Res] M T K V Run.
- exact(public_set_high_key s t hp r key (Word value) ret R H A B Hi Fit M T K V Run).
- exact(resident_query_truncate_result s t hp r key value ret R H A B Res M T K V Run).
Qed.

Theorem read_group_insert {F}(s t:state 64 F)hp owns r rows key value ret:
truncate_row s hp r ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
read_query hp r key ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\truncate_row t stop(replace_arrays r new) /\reusable_instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros Row(Items & Pairs) Different Bounds Q H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_ & Sep).
assert(Full:apart_from(other_segments owns rows)r).
{ intros b n c k [O|(q & In & S)] C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In) _ _ _ _ S C)]. }
assert(Safe:forall b n,other_segments owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(reusable_table_contents_segments _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base & Width & Wide & Rep) & Shape).
pose proof Rep as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
set(a0:=table_arrays_at r).
assert(Frame:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L & Sz & End).
exact(reusable_set_segment s t hp r key value ret(proj1 Row) H Hi M T K V Run b n x L Sz End
(proj1(apart_as_segments _ _)Full b n O) C). }
destruct(setter_layout_globals s t hp ret M H Ah Hi Run)as(_ & stop & P & Al & Span).
assert(Result:exists a, (replace_arrays r a=r \/w2n hp<=w2n(array_keys a)) /\
truncate_row t stop(replace_arrays r a) /\apart_from(other_segments owns rows)(replace_arrays r a)).
{ destruct(read_result s t hp r key value ret Row H Ah Hi Q M T K V Run)
as[Same|(ns & ord & top & Ptr & _ & Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(raise_row_bound _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold heap_ptr_at in Ptr,P;rewrite P in Ptr;injection Ptr as <-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(apart_relocated t _ r hp stop ns ord Full (fun b n O=>proj2(proj2(Safe b n O))) Grown). }
destruct Result as(a & Origin & Strong & Apart).
set(fresh:=replace_arrays r a)in *.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q [<-|In].
+ split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O) C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(reusable_contents_frame s t hp stop _ _ _ (table_lanes q) _ Rq (proj1 Span) Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q [<-|Ip][<-|Iq] Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply apart_instances;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq) Ne).
Qed.

Local Abbreviation body:=(function_body guestFn_htab_set).
 
Theorem read_directory_insert {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
read_query hp dst key ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
truncate_row s hp dst ->reusable_instance_group s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
truncate_row t top (replace_arrays dst arrays) /\reusable_instance_group t top owns(replace_arrays dst arrays::rows) /\
(forall r,List.In r(replace_arrays dst arrays::rows) ->catalog_separates_table more records zones r) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,other_segments owns rows b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Rq ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=directory_read_piece s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:reusable_instance_group s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|Piece] Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(catalog_pieces_apart s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Main|Piece];[exact(Bounds b len Main)|exact(directory_piece_bounds s hp directory segments records zones Dir b len Piece)]. }
destruct(read_group_insert s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,external_regions;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split;[exact Origin|split]]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(catalog_directory_piece_frame s t hp top directory segments more records zones Dir Ms D Byte Ptr (proj1 Span)
Shape).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(body,s)(proj1 Ms) eq_refl _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr (or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
+ intros r [<-|In].
* exact(catalog_relocated_reusable s t hp top directory segments records zones dst (replace_arrays dst arrays) Dir
(Sep dst (or_introl eq_refl))(proj1 NewStrong) eq_refl Origin).
* intros b len Seg;destruct(Sep r (or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a (or_introl(or_intror Piece))Cell)|].
intros b len a [O|PeerRow] Cell.
* exact(Keep b len a (or_introl(or_introl O))Cell).
* exact(Keep b len a (or_intror PeerRow)Cell).
Qed.
End Qa2W.

Module Qa2X.
Import Qa5y QaGx QaY1 Qap.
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
Import Qaw Qp5 Qa2W QaC5 Qa3 QIA Qby Qas QiJ Qds QjV QOG Qb8 QY QT QaW QU Qbn QZ QbU QQ QkC QqW Qa2 Qbd QbL QaET QkL QaH QaQ QN Qam Qar QeS Qtd QaJ Qfe Qad QaX Qgo Qbe QaS Qb2 QbV.
Open Scope N_scope.
Local Abbreviation setter := (function_body guestFn_htab_set).
Local Opaque guest_table evaluate.

 
Definition query_tx_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,heap_ptr_at s hp /\table_address r=dst /\truncate_row s hp r /\read_query hp r key.
Lemma query_tx_key_at {F}(s:state 64 F)dst key hp r:
query_tx_key s dst key ->heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
truncate_row s hp r /\read_query hp r key.
Proof.
intros(h & q & H & A & R & K) P E I.
assert(q=r)by(apply(reusable_address_unique s h hp q r(proj1 R)I);congruence).
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.

Theorem query_tx_tables {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
List.In spec tx_rows ->query_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Tin Supported D ArgD Key Val Run.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & target & post & Fresh & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
destruct(query_tx_key_at s dst key hp target Supported Ptr ltac:(congruence) Rt)as(Rq & J).
assert(Ne:forall q,List.In q(front++tail) ->table_address target<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (target::front++tail)
(fun r=>proj2(middle_members front tail target r)) Gr)as Group.
destruct(read_group_insert s t hp owns target (front++tail) key value ret Rq Group Ne Bounds J Ptr A Max M ltac:(congruence) Key Val Run)
as(top & arrays & P & Al & Span & Origin & Ready & Members & Keep).
pose proof(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members front tail (replace_arrays target arrays)r)) Members)as Final.
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(reusable_bound_rows_agree s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q (proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a (or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,(pre++replace_arrays target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre target post arrays);rewrite <-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(old++(pre++replace_arrays target arrays::post))++warm=front++replace_arrays target arrays::tail)by(unfold front,tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem query_runtime_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->query_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M (Runtime & Cat & Prot & hs & st & Hs & Nx & Rst & Upper) Tin Mut Supported D Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(query_tx_tables s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Reads).
assert(hs=hp)by(unfold heap_ptr_at in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder & SApart & SBuf).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len \/instance_segments st b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|[Ix|Ix]] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(query_tx_key_at s dst key hp item Supported H ltac:(congruence) RR)as(Rdy & JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(read_directory_insert s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value JK Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & Origin & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:instance_ready t top st).
{ destruct Rst as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st))).
{ rewrite(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 10)(function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run);exact Nx. }
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows freshNew).
{ apply(updated_row_bindings t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=old)by(apply(reusable_bound_rows_agree t hp' top bs _ _ _ B' Bot);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(reusable_bound_rows_agree t hp' top tx _ _ _ T' Bft);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
- exact(SApart b len p bytes (or_introl Prefix)Part).
- exact(SApart b len p bytes (or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold segment_apart in *;tauto. }
exists top,more,records,zones,old,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact Bot|split;[exact Bft|]]]].
split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(mutable_field_apart s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold gas_cell in Same|-*;rewrite (proj2 Tframe) in Same.
+ change(memory s(tx+n2w i)%w=Word(table_address item))in Same;congruence.
+ unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** refine(catalog_reads_before_frame s t hp top directory parts more records zones (w2n fence) index Dir Reads _ IndexName (block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto)) IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.

Theorem beacon_query_tx_set {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
query_tx_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M (Pair & (Warm0 & Fields) & Old) Spec Mut Slot Target T K V Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(query_runtime_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key value ret owns
(fun b len O=>O) M Pair Spec Mut Target Slot T K V Run)as(After & Words).
pose proof(proj1 Pair)as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold contained_word in *;lia].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros x E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.
End Qa2X.

Module Qcys.
Import Qa2W.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbI QT QU Qaet Qacy QQ QqW QOH QaH Qam Qar QeS Qad QaX Qb2 Qae.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem payment_ordered_insertion {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
List.NoDup(map table_address(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(read_query hp dst key \/((forall x,query_words key(table_bytes dst)x ->exists b len,other_segments owns(pre++post)b len /\contained_word b len x) /\
w2n key+table_bytes dst<=dimword 64)) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->truncate_row s hp dst ->
reusable_instance_group s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
truncate_row t top(replace_arrays dst arrays) /\reusable_instance_group t top owns(pre++replace_arrays dst arrays::post) /\
forall b len x,other_segments owns(pre++post)b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->table_address dst<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address dst) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (dst::pre++post)
(fun r=>proj2(middle_members pre post dst r)) G)as Group.
destruct Query as[Resident|(Query & Fit)];
[pose proof(read_group_insert s t hp owns dst (pre++post) key value rv Ready Group Ne Bounds Resident H Al Max M T K V Run)as Step
|pose proof(insert_linked_row_with_reusable_peers s t hp owns dst (pre++post) key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)as Step];
destruct Step as(top & arrays & P & A & Span & Origin & New & Rows & Frame);
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame))))));
exact(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members pre post (replace_arrays dst arrays)r)) Rows).
Qed.
End Qcys.

Module QaGZ.
Import Qa2X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbI Qa3 QY Qh6 QT QU QZ QbzF QQ Qa2 QbL QaH QaQ QN Qam Qar QaJ Qad Qgo Qbe QaS Qd4 Qb2 Qdp Qfl.
Import Qcys QPr.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma payment_resident_query {F}(s:state 64 F) tab key:
resident_tx_key s tab key ->query_tx_key s tab key.
Proof.
intros(h & r & H & A & R & Q);exists h,r;exact(conj H(conj A(conj R(or_intror Q)))).
Qed.

Theorem payment_runtime_set_by {F}(s t:state 64 F)bs tx msg fence first (extra:word 64->N->Prop) (in_block:bool) row tab key value ret:
runtime_tables_owning s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
(query_tx_key s tab key \/ (w2n key+record_key_size row<=dimword 64 /\
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a))) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
caller_table_links t.
Proof.
intros (hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Links BlockOnly Member Slot M T K V KeyInput Run.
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
destruct(payment_ordered_insertion s t hp extra pre item post key value ret M Arg K V Unique Range
ltac:(destruct KeyInput as[Res|(Fit & Query)];
[left;exact(proj2(query_tx_key_at s tab key hp item Res H ltac:(congruence) (proj1 Live)))
|right;rewrite Size;split;[|exact Fit];intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C]])
H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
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
assert(Next:forall r,List.In r(old++fresh) ->truncate_row s hp r ->
exists q,table_address q=table_address r /\table_bytes q=table_bytes r /\truncate_row t stop q).
{ intros r I Tr;rewrite ListEq in I;apply in_app_iff in I.
assert(Peer:r=item \/List.In r(pre++post))by(destruct I as[I|[<-|I]];[right|auto|right];apply in_or_app;auto).
destruct Peer as[->|Ip];[exists(replace_arrays item a);exact(conj eq_refl(conj eq_refl New))|].
exists r;split;[reflexivity|split;[reflexivity|]];
apply(widen_truncate_row t hp stop r ltac:(lia));apply(truncate_row_segments s t hp r Tr Dom Byte);
intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj Ip Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as <-;rewrite Tt in Tg;injection Tg as <-.
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(proj2 Tframe);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z & A & _ & Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold gas_cell in *;rewrite(proj2 Tframe);[exact Sr|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block Bin)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(reusable_address_unique s hp hp br q(proj1 Rb)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(gas_cell s bs 72=Word(table_address q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z & A & Wz & Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D & WordS);split;[now rewrite Dom|].
unfold gas_cell in *;rewrite(proj2 Bframe);[exact WordS|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem payment_runtime_set {F}(s t:state 64 F)bs tx msg fence first (extra:word 64->N->Prop) (in_block:bool) row tab key value ret:
runtime_tables_owning s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
caller_table_links t.
Proof.
intros R B T W Eq InRow Cell M Tab K V Fit Query Run.
exact(payment_runtime_set_by s t bs tx msg fence first extra in_block row tab key value ret R B T W Eq InRow Cell M Tab K V (or_intror(conj Fit Query)) Run).
Qed.
End QaGZ.

Module Qcyt.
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
Import Qc1 Qby QT QaW QU Qv6 Qn4 Qdh QQ Qia Qi4 QaH QN Qam QsM Qar Qke Qad.
Open Scope N_scope.
Local Opaque guest_table evaluate.

 
Theorem pop_inner_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first inners r key ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) \/
exists value,has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros M (hp & old & fresh & warm & Layen) Ext Ir T K Run0.
destruct(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inners r Ext Ir hp old fresh warm Layen)
as(Rs & Apart).
pose proof Layen as(Hen & Al & Lim & _).
destruct Run0 as[Run|(value & V & Run)].
- pose proof(runtime_delete_writes s t r hp ret Rs(proj1 M)T Run)as Writes.
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at in *;rewrite(Qi4.delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;tauto)(proj1 M)Run);exact Hen).
assert(LK:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply Writes;intros(c & k & Seg & Cin).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & _ & _ & _ & Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layen Ht Al (conj(N.le_refl _)Lim) _ _ D B LK);apply Keys;cbn;tauto.
- destruct(setter_layout_globals s t hp ret M Hen Al Lim Run)as(Names & top & Ht & Alt & Span).
assert(LK:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(separated_row_set_word s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & Lb & Ln & Eb & Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(apart_as_segments _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layen Ht Alt Span _ _ D B LK);apply Keys;cbn;tauto.
Qed.
End Qcyt.

Module QbHJ.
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
Import Qaw Qit QaeW QmL QaGY QPr Qas QY QU Qv6 Qre QoG QiL Qdh QQ Qahd Qac Qb3p Qwm QbHI QbMi QaGZ QCl QaQ QN Qar Qad Qdp.
Import QT Quz Qhw Qia Qi4 Qam QaW Qg4.
Import Qc1 QbWZ Qcyt QaE.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem payment_journal_iteration {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv:
let builder:=BuilderKeyBuffer buf in
mapped w ->caller_table_links w ->
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->(caller_table_links u /\epilogue_protected w u) /\
preserves_reservations w u bs tx msg fence first /\group_pass w u log.
Proof.
intros builder Mw Links LiveW Guard Nz B.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & (h & os & fs & ws & Lay) & _ & Ext & Cv).
destruct(journal_guard_live w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(restore_physical_table_update(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite FrEn;exact Mw).
pose proof Lay as(H & Al & Lim & _).
assert(Floor:pointer_floor(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q & Iq & <-).
destruct(inner_extended_sep w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low & _) & _).
change(0+96<=w2n(table_address q));unfold sourceBase in Low;lia. }
pose proof(selected_undo_target w bs pl rows n bo arr tx log buf buf buf msg fence first 0 (n2w 0) (n2w 0) address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
assert(Mem:memory en=memory w)by exact(f_equal (@memory _ _) FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal (@memaddrs _ _) FrEn).
assert(Byte:be en=be w)by exact(f_equal (@be _ _) FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)FrEn).
assert(P:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals w)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals w)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Old:runtime_tables_owning w bs tx msg fence first owns)by(exists h,os,fs,ws;exact Lay).
assert(R:runtime_tables_owning en bs tx msg fence first owns).
{ exists h,os,fs,ws;exact(runtime_lookup_layout_frame w en bs pl rows n bo arr tx log builder msg fence first h h os fs ws
Lay P Al (conj(N.le_refl _)Lim) Bs Ts Dom Byte ltac:(intros;now rewrite Mem)). }
assert(ExtEn:inner_extended en bs pl rows n bo arr tx log builder msg fence first Lw).
{ intros top oldRows fresh warm E.
pose proof E as(Top & Alt & Max & _).
assert(Eq:top=h)by(unfold heap_ptr_at in Top,P;rewrite P in Top;injection Top as ->;reflexivity).
subst top.
destruct(Ext h oldRows fresh warm (runtime_lookup_layout_frame en w bs pl rows n bo arr tx log builder msg fence first h h oldRows fresh warm
E H Al (conj(N.le_refl _)Lim)(eq_sym Bs)(eq_sym Ts)(eq_sym Dom)(eq_sym Byte)ltac:(intros;now rewrite Mem)))as(G & Ne).
exact(conj(group_data w en _ _ _ Mem Dom Byte G)Ne). }
assert(Ln:caller_table_links en).
{ refine(payment_runtime_frame w en bs tx msg fence first owns h h Old _ Links).
constructor;[exact H|exact P|exact Al|exact(conj(N.le_refl _)Lim)|exact Bs|exact Ts|exact Dom|exact Byte|intros;now rewrite Mem]. }
assert(Bown:owns bs 80)by(left;left;left;auto).
assert(Town:owns tx 72)by(left;right;auto).
split.
2:{
assert(Update:evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,has_word en(strlit "value")value /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))).
{ destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]. }
destruct Target as(h0 & rr & Hh & Addr & Row & Zone & Which).
assert(h0=h)by(unfold heap_ptr_at in Hh,P;rewrite Hh in P;now injection P);subst h0.
split.
- refine(preserve_reservations_trans w en u _ _ _ _ _ (preserve_reservations_count w en _ _ _ _ _ count FrEn)
(preserve_reservations_trans en fin u _ _ _ _ _ _ (preserve_reservations_frame fin u _ _ _ _ _ FrU))).
destruct Which as[(off & Ioff & Slot)|(Reg & _)].
+ destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq);rewrite <-Eq in Slot.
destruct Update as[Del|(v & V & SetRun)].
* exact(delete_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv
Men R Tin Slot (ex_intro _ h(ex_intro _ rr(conj P(conj Addr Row)))) T Del).
* exact(set_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec tab key v rv
Men R Tin Slot (ex_intro _ h(ex_intro _ rr(conj P(conj Addr(conj Row Zone))))) T K V SetRun).
+ destruct(Cv tab Reg)as(r0 & Ir & E).
exact(pop_inner_reservations en fin bs pl rows n bo arr tx log builder msg fence first Lw r0 key rv
Men R ExtEn Ir ltac:(now rewrite E) K Update).
- apply(pass_end w fin u log FrU).
intros b len extra Lo Size Fit Gr.
assert(Regs:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
destruct Old as(h1 & _ & _ & _ & P1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in P1;rewrite H in P1;injection P1 as <-.
destruct(Bounds _ _ Regs)as(Lg & _ & Bound).
exact(journal_group_step w en fin log b len extra tab count h rr key rv Gr Lo Size (Fit h H)
Lg Bound Count CapW Lt Tab FrEn Men P Addr Row Zone T K Update). }
split.
2:{
refine(epilogue_trans w fin u _ (epilogue_frame fin u FrU)).
apply(epilogue_trans w en fin).
- refine(epilogue_trans w (set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) en _ (epilogue_frame _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low (p & Ptr0 & Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Ptr0. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h0 & rr & Hh & Addr & Row & _).
assert(h0=h)by(unfold heap_ptr_at in Hh,P;rewrite Hh in P;now injection P);subst h0.
rewrite <-Addr in T.
split;[|split].
3:{ destruct Branch as[(At & Eval)|(At & Eval & Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low (p & Ptr0 & Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;auto)(proj1 Men) Eval);exact Ptr0.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(setter_keeps_frontier low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ intros a A;apply(runtime_delete_writes en fin rr h rv (proj1 Row)(proj1 Men)T Eval).
intros(c & len & Seg & C);pose proof(row_segments_below en h rr c len Row Seg);unfold contained_word in C;lia.
+ assert(V:has_word en(strlit "value")old).
{ unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0. }
exact(reusable_set_high en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Men) Eval).
+ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Men) Eval). }
apply(caller_table_links_frame fin u FrU).
destruct Target as(h0 & row & Hp & Addr & Row & Zone & [(off & Ioff & Slot)|(Reg & _)]).
- destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq).
rewrite <-Eq in Slot.
destruct Branch as[(_ & Ev)|(_ & Ev & Value)].
+ exact(payment_runtime_delete en fin bs tx msg fence first owns spec tab rv R Bown Town Ln Tin Slot Men T Ev).
+ assert(V:has_word en(strlit "value")old)by(unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0).
exact(payment_runtime_set_by en fin bs tx msg fence first owns false spec tab key old rv R Bown Town Ln
ltac:(intro Bad;discriminate Bad) Tin Slot Men T K V
(or_introl(payment_resident_query en tab key (resident_from_undo en tab key (ex_intro _ h0(ex_intro _ row(conj Hp(conj Addr(conj Row Zone)))))))) Ev).
- destruct(Cv tab Reg)as(r & Ir & E).
assert(Arg:has_word en(strlit "t")(table_address r))by(now rewrite E).
destruct Branch as[(_ & Ev)|(_ & Ev & Value)].
+ pose proof(inner_rollback_extended en fin bs pl rows n bo arr tx log builder msg fence first Lw r key rv true
ExtEn Ir R Men Arg K ltac:(intro Bad;discriminate Bad) Ev)as Post.
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & Bf & _).
apply(payment_peer_links en fin bs tx msg fence first owns R Bown Town Ln Post D Bf).
refine(payment_peer_write en fin bs pl rows n bo arr tx log builder msg fence first _ rv R Men (or_intror eq_refl) _ Ev).
exists Lw,r;split;[exact ExtEn|split;[exact Ir|split;[exact Arg|intro Bad;discriminate Bad]]].
+ assert(V:has_word en(strlit "value")old)by(unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0).
pose proof(inner_rollback_extended en fin bs pl rows n bo arr tx log builder msg fence first Lw r key rv false
ExtEn Ir R Men Arg K (fun _=>ex_intro _ old V) Ev)as Post.
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & Bf & _).
apply(payment_peer_links en fin bs tx msg fence first owns R Bown Town Ln Post D Bf).
refine(payment_peer_write en fin bs pl rows n bo arr tx log builder msg fence first _ rv R Men (or_introl eq_refl) _ Ev).
exists Lw,r;exact(conj ExtEn(conj Ir(conj Arg(fun _=>ex_intro _ key(ex_intro _ old(conj K V)))))).
Qed.
End QbHJ.

Module Qamg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qam Qad QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QaH QbL.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QiL QaE QoG.
Import QaeW Qre QaQ Qbe QaGY.
Lemma select_journal_rows (P:word 64->Prop)(rows:list table_instance):
exists selected,List.NoDup(map table_address selected) /\
(forall r,List.In r selected ->List.In r rows /\P(table_address r)) /\
(forall tab,P tab ->List.In tab(map table_address rows) ->List.In tab(map table_address selected)).
Proof.
induction rows as[|r rows (xs & ND & Sub & Cover)].
- exists [];split;[constructor|split;intros;contradiction].
- destruct(classic(P(table_address r) /\~List.In(table_address r)(map table_address xs)))as[(Yes & Fresh)|Skip].
+ exists(r::xs);split;[constructor;assumption|split].
* intros q [<-|I];[split;[now left|exact Yes]|destruct(Sub q I);split;auto;now right].
* intros t Pt [E|I];[now left|right;exact(Cover t Pt I)].
+ exists xs;split;[exact ND|split].
* intros q I;destruct(Sub q I);split;auto;now right.
* intros t Pt [<-|I];[apply NNPP;intro N;exact(Skip(conj Pt N))|exact(Cover t Pt I)].
Qed.

Definition journal_separated {F}(x:state 64 F)tx log b len:=
forall count i hp r,FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n i<w2n count ->
gas_cell x(journal_slot log i)0=Word(table_address r) ->
heap_ptr_at x hp ->reusable_instance_ready x hp r ->
~(exists off,List.In off [16;32;48;64] /\gas_cell x tx off=Word(table_address r)) ->
forall c k,instance_segments r c k ->segment_apart b len c k.

Import QoW.
Theorem tracked_from_live {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior owns b len (extra:word 64->Prop):
rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
runtime_tables_owning x bs tx msg fence first owns ->owns b len ->
journal_separated x tx log b len ->
(forall t,extra t ->registered_storage_table prior t) ->
(forall hp r,heap_ptr_at x hp ->reusable_instance_ready x hp r ->extra(table_address r) ->
forall c k,instance_segments r c k ->segment_apart b len c k) ->
tracked_group x log b len extra.
Proof.
intros(count & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv)
(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _) O Sep Regs Clear.
pose proof Lay as(H & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & Bind & _).
destruct(Ext hp old fresh warm Lay)as(Group & _).
set(allrows:=inners++(old++fresh)++warm).
set(P:=fun tab=>extra tab \/ exists i,w2n i<w2n count /\gas_cell x(journal_slot log i)0=Word tab).
destruct(select_journal_rows P allrows)as(items & ND & Sub & Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _ (conj ND _)))))).
- split.
+ intros r I;destruct(Sub r I)as(J & Q).
destruct(proj1 Group r J)as(R & Apart);split;[exact R|].
intros d l c k [[-> ->]|[-> ->]] Seg.
* destruct Q as[X|(i & Lt & T)];[exact(Clear hp r H R X c k Seg)|].
destruct(classic(exists off,List.In off [16;32;48;64] /\gas_cell x tx off=Word(table_address r)))as[(off & Io & S)|No].
-- destruct(journal_mutable_spec off Io)as(spec & Tin & _ & Eq);subst off.
destruct(row_binding_member x tx _ _ spec Tx Tin)as(pre & q & post & E & ((_ & Sl) & _)).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Aq).
assert(q=r)by(apply(reusable_address_unique x h hp q r Rq R);congruence).
subst q;exact(Aq b len c k O Seg).
-- exact(Sep count i hp r N Lt T H R No c k Seg).
* apply(Apart log journal_bytes c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+ intros r q Ir Iq;exact(proj2 Group r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split.
2:{ intros t X;apply Cover;[now left|apply in_map_iff].
destruct(Cv t(Regs t X))as(q & I & E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left]. }
intros i tab Lt T;apply Cover;[right;exists i;auto|].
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

Theorem group_from_live {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo owns b len:
floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
runtime_tables_owning x bs tx msg fence first owns ->owns b len ->
journal_separated x tx log b len ->journal_group x log b len.
Proof.
intros(prior & R & _) Rt O Sep.
exact(tracked_from_live x bs pl rows n bo arr tx log address builder msg fence first prior owns b len
(fun _=>False) R Rt O Sep ltac:(intros;contradiction) ltac:(intros;contradiction)).
Qed.

Lemma tracked_apart {F}(x:state 64 F)log b len extra hp r:
tracked_group x log b len extra ->heap_ptr_at x hp ->reusable_instance_ready x hp r ->
extra(table_address r) ->forall c k,instance_segments r c k ->segment_apart b len c k.
Proof.
intros(h & items & count & _ & _ & _ & _ & Gr & _ & _ & Cover) H R X.
apply Cover in X;apply in_map_iff in X as(q & Eq & I).
destruct(proj1 Gr q I)as(Rq & Aq).
assert(q=r)by(exact(reusable_address_unique x h hp q r Rq R Eq));subst q.
intros c k S;exact(Aq b len c k (or_introl(conj eq_refl eq_refl)) S).
Qed.
End Qamg.

Module Q5B.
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
Import Qaw Qit Qas QT Qd5 QKR Qr7 QaEj QaE QcM QiL QQ QbHJ QN QaJ Qdp.
Import QmL Qc1 QaeW Qac Qad QkA.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem payment_restore_iterations {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
witer journal_guard journal_body en last ->
mapped last /\caller_table_links last /\epilogue_protected en last /\
preserves_reservations en last bs tx msg fence first /\group_pass en last log.
Proof.
intros builder M Links (Before & After & Bo & Arr & _) (rn & prior & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) W.
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact(conj M(conj Links(conj(epilogue_frame _ _ eq_refl)(conj
(preserve_reservations_frame en en bs tx msg fence first eq_refl)(pass_frame en en log eq_refl))))).
- destruct IH as(Mw & Lw & Pw & Pass & Group).
pose proof(restore_head_live_p en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia) Ord Low Cap N Dir Hist Regs Before ltac:(lia) Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(byte_flow_sound journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r;split;[exact(mapped_preserved _ _ _ _ B Mw)|].
destruct(payment_journal_iteration w u bs pl rows n bo arr tx log buf address msg fence first prior wv Mw Lw Live Guard Nz B)as((Lu & Pu) & Move & Step).
refine(conj Lu(conj(epilogue_trans en w u Pw Pu)(conj
(preserve_reservations_trans en w u bs tx msg fence first Pass Move) _))).
intros b len extra Lo Size Fit Gr.
destruct(Group b len extra Lo Size Fit Gr)as(Gw & Keep).
assert(FitW:forall p,heap_ptr_at w p ->w2n b+len<=w2n p).
{ intros p P.
destruct Rt as(h0 & _ & _ & _ & Ptr & _ & Lim & _).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj Ptr(conj(N.le_refl _)Lim))))as(hw & Hw & Lhw & _).
unfold heap_ptr_at in P;rewrite P in Hw;injection Hw as <-.
specialize(Fit h0 Ptr);lia. }
destruct(Step b len extra Lo Size FitW Gw)as(Gu & Keep').
split;[exact Gu|intros a A;exact(eq_trans(Keep' a A)(Keep a A))].
Qed.

Theorem payment_restore_live {F}(en z:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor rv:
let builder:=BuilderKeyBuffer buf in
mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
evaluate(function_body guestFn_state_restore,en)=(Some(panSem.Return rv),z) ->caller_table_links z /\epilogue_protected en z.
Proof.
intros builder M Links Bounds Live Run.
destruct(restore_exit en z _ Run)as(last & W & _ & ->).
destruct(payment_restore_iterations en last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds Live W)as(_ & L & P & _).
exact(conj(caller_table_links_frame last (empty_locals last) eq_refl L)
(epilogue_trans en last _ P(epilogue_frame _ _ eq_refl))).
Qed.
End Q5B.

Module Qa2Y.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import Qaw QaeW Qamg QmL Qc5 Qr7 Qre QZ Qaq QbL QbE Qam Qad Qae.
Open Scope N_scope.
Import alignment.

Lemma journal_region_apart {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior b len:
rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
journal_separated x tx log b len.
Proof.
intros(count & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv) Ob cnt i h r E Lt T H R No c k Seg.
rewrite N in E;injection E as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q & I & A).
destruct(Ext hp old fresh warm Lay)as(Group & _).
destruct(proj1 Group q (in_or_app _ _ _ (or_introl I)))as(Rq & Aq).
assert(q=r)by exact(reusable_address_unique x hp h q r Rq R A).
subst q;exact(Aq b len c k Ob Seg).
Qed.

Lemma journal_message_words {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first:
rollback_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
group_pass x y log ->forall off,off+8<=176 ->gas_cell y msg off=gas_cell x msg off.
Proof.
intros Live Pass.
destruct(rollback_live_some_p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(prior & L).
pose proof L as(_ & _ & _ & _ & _ & _ & Rt & _).
set(len:=w2n first-w2n fence).
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first fence len)by(right;split;reflexivity).
pose proof(journal_region_apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L O)as Sep.
pose proof(tracked_from_live x bs pl rows n bo arr tx log address builder msg fence first prior
(message_table_regions bs pl rows n bo arr tx log builder fence first) fence len
(fun _=>False) L Rt O Sep (fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct Rt as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & Lo & MsgEnd & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds _ _ O)as(B & Size & Fit).
assert(U:forall hp,heap_ptr_at x hp ->w2n fence+len<=w2n hp).
{ intros hp P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-;exact Fit. }
destruct(Pass fence len _ B Size U G)as(_ & Keep).
intros off Small;unfold gas_cell;apply Keep;unfold contained_word,len;
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.

Lemma journal_message_links {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first child:
rollback_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
epilogue_protected x y ->group_pass x y log ->frame_record child ->
child_message_links x child msg ->child_message_links y child msg.
Proof.
intros Live (High & _) Pass (Scratch & End & _) (Ac & St).
change(w2n child+280<=2965299200)in End.
assert(C:forall off,off<=176 ->load_table(memory y)child off=load_table(memory x)child off).
{ intros off Small;unfold load_table;f_equal;apply High;change(w2n heap_limit)with scratchStart;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->load_table(memory y)msg off=load_table(memory x)msg off).
{ intros off Small;unfold load_table;f_equal.
exact(journal_message_words x y bs pl rows n bo arr tx log address builder msg fence first Live Pass off Small). }
unfold child_message_links;rewrite !C,!M by lia;auto.
Qed.
End Qa2Y.

Module Qa0n.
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
Import Qaw Qv6 QEM Qn4 QDu QnR Qbh QaH QaQ QN Qam Qar Qad.
Open Scope N_scope.
Local Opaque guest_table evaluate.


 
Lemma own_inner_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_tables_owning s bs tx msg fence first
(layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
Proof.
intros(hp & old & fresh & warm & Lay) Ext.
destruct(Ext hp old fresh warm Lay)as(G & Ne).
destruct Lay as(H & A & Hi & B & T & Fm & M & End & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Hi(conj B(conj T(conj Fm(conj M(conj End(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
- split;[|exact(proj2 Gr)].
intros r I;split;[exact(proj1(proj1 Gr r I))|].
intros b len c k[Own|(q & Q & Seg)] Sr;[exact(proj2(proj1 Gr r I) _ _ _ _ Own Sr)|].
exact(proj2 G r q(in_or_app _ _ _(or_intror I))(in_or_app _ _ _(or_introl Q))
(fun E=>Ne q r Q I(eq_sym E)) _ _ _ _ Seg Sr).
- intros b len[Own|(r & I & Seg)];[exact(Bounds b len Own)|].
destruct(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))as(Base & _ & Str & Rep).
exact(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg).
Qed.

 
Lemma restore_inner_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first L hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b len a,List.In r L ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first
(layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L) ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros(h & prev & fresh0 & warm0 & Init) Ext H Pt Grow Dom Byte Keep
(hq & o2 & f2 & w2 & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _)
ht old fresh warm Lay.
pose proof(heap_fold s hp h H(proj1 Init))as Eq;subst h.
pose proof(heap_fold t stop hq Pt Hq)as Eq;subst hq.
pose proof(heap_fold t stop ht Pt(proj1 Lay))as Eq;subst ht.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & Gr & _).
assert(RdL:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr x I))).
assert(RdO:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:old=o2)by(apply(rows_unique t bs _ stop stop old o2 Bl Bo);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:fresh=f2)by(apply(rows_unique t tx _ stop stop fresh f2 Tl To);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:warm=w2)by(apply(rows_unique t msg _ stop stop warm w2 Wl Wo);intros x I;[apply RdL|apply RdO];apply in_or_app;right;exact I).
subst o2 f2 w2.
pose proof(proj1(Ext hp prev fresh0 warm0 Init))as G0.
pose proof(group_sub s hp _ _ L (fun x I=>in_or_app _ _ _(or_introl I)) G0)as Sub.
pose proof(runtime_group_data_frame s t hp stop _ L Sub Grow Dom Byte Keep)as G.
assert(Cross:forall r q,List.In r L ->List.In q((old++fresh)++warm) ->apart_from(instance_segments r)q).
{ intros r q I J b len c k Sr Sq.
apply(proj2(proj1 Gr2 q J) b len c k);[right;exists r;auto|exact Sq]. }
split.
- split.
+ intros r I;apply in_app_or in I as[I|I];[exact(proj1 G r I)|exact(proj1 Gr r I)].
+ intros r q I J Ne;apply in_app_or in I as[I|I];apply in_app_or in J as[J|J].
* exact(proj2 G r q I J Ne).
* intros b len c k Sq Sr;pose proof(Cross r q I J c k b len Sr Sq);unfold segment_apart in *;lia.
* exact(Cross q r J I).
* exact(proj2 Gr r q I J Ne).
- intros r q I J E.
pose proof(Cross r q I J (table_address r) 88 (table_address q) 88
(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as Dis.
unfold segment_apart in Dis;rewrite E in Dis;lia.
Qed.
End Qa0n.

Module QAH.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QJ Qac QU QbA QbF Qbf Qa0 QhV QY Qaq Qas QaK QcX QjD Qqb Qtc Qc5 QqB Qdp Qd5 Qr7 QaR Qb1.

Open Scope N_scope.

 
Definition live_replay_data {F}(s:state 64 F)child:=exists bs pl rows n bo arr tx log buf address msg fence first floor,
caller_table_links s /\creation_journal_bounds bs tx log bo arr floor /\
rollback_live s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first /\
frame_record child /\child_message_links s child msg.
 
Definition replay_head {F}(s:state 64 F)child:=~unchanged_epilogue_entry s \/gas_cell s child 160<>panSem.Word(n2w 0).

 
Definition creation_kept {F}(ready mid:state 64 F)(rec child:word 64):Prop:=
nested_child_rows mid child /\
(forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory ready a) /\
spendable mid child<=spendable ready child.
Definition clean_creation_effects {F}(start:state 64 F)(cut:N):Prop:=
forall fin ready mid child rec,reached QG.entry_call start QcX.finish_body fin ->active_child fin child ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
reached QcX.finish_body fin creation_finish_prefix ready ->state_frame ready=state_frame fin ->
has_word ready(strlit "child")child ->has_word ready(strlit "kind")(n2w 2) ->gas_cell ready child 160=panSem.Word(n2w 0) ->
nested_child_rows ready child ->evaluate(creation_finish_prefix,ready)=(None,mid) ->cut<=clock mid ->creation_kept ready mid rec child.

 
Definition rollback_heads_from {F}(start:state 64 F)(cut:N):Prop:=
(forall head pre child,reached QG.entry_call start driver head ->Qb1.driver_prefix head pre ->enters_loop frame_guard pre=true ->
cut+1<=clock pre ->active_child(dec_clock pre)child ->nested_child_rows(dec_clock pre)child) /\
(forall head pre site fin child,reached QG.entry_call start driver head ->Qb1.driver_prefix head pre ->enters_loop frame_guard pre=true ->
cut+1<=clock pre ->follows_route finish_edges frame_iteration(dec_clock pre)finish_invocation site ->state_frame fin=state_frame site ->
reached QG.entry_call start QcX.finish_body fin ->active_child(dec_clock pre)child ->
replay_head(dec_clock pre)child ->live_replay_data(dec_clock pre)child) /\
clean_creation_effects start cut.
End QAH.

Module Qabc.
Import Lia.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ QoG Quy QanA QoW Qar.
Import alignment.
Import QQ QakU QRF Qb2 Qj4 QkQ Qjz Qcg Qae QZ QaG Qac8 Qab QaX Qad Qhw Qac QlT Qbj Qa2.
Import Qbh QaBt QAZ QtD Qah Qrt QaD Qjm Qke QPj Qi4 QfE Qbb QAU Qd4.
Import QaIG QAt Qy5 QaE QiL QaFs.
Import QCt QaMy QatP QBx QaZ ProtectedGlobal Qhl.
Import QCA QcM Qaf QaA.
Import QCl QBg QawW Qam.

Import QAw QaTG.
Import Qb3b.
Import QaRy QazW.
Import QaUE.
Import QaWo QCQ.
Import QAj Qwe.
Import Qaa Qxp QbE Qaq QwI Qgh QAs QaQ Qbs Qazx QaIH.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import QbT QlM QeJ QdG Qap.
Import QnR QeK QhH QkR QjB Qaj QhG Qbl.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 QbE Qaq Qjq Qax Qbi QB2 QN Qa6 Qbv QaE.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QcM QCA QCt QCQ Qhw Qab QBg Qrt.
Import QxU Qac.
Import Qar Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM QaH.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QQ QaA QwR.
Import QFx.
Import Qto QAc QsM Qke.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qd4 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHB.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QI6 QkA QuM QGc QiL.
Import QHZ QGv QHF QIZ Qr7 QKR QbsE QAj Qxp QwI Qwe QoW Qam QoG QZ QgU.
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
Import Qaw Qit Qas QT Qd5 QKR Qr7 QaEj QaE QcM QiL QQ QbHJ QN QaJ Qdp.
Import QmL Qc1 QaeW Qac Qad QkA.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import Qaw QaeW Qamg QmL Qc5 Qr7 Qre QZ Qaq QbL QbE Qam Qad Qae.
Import alignment.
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
Import Qaw Qv6 QEM Qn4 QDu QnR Qbh QaH QaQ QN Qam Qar Qad.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qrj.
Import Qaw Qbn.
Import Qco.
Import QkN Qjm QuG Qia QaH Qbh Qeh Qb5 Qg0 Qn8 ProtectedGlobal Qah.
Import QL5 QwG QJc Qcg Qlz Qb2.
Import Qaq QbL Qgh QaAc QbE.
Import QaIH QaQ Qrt QwI QoW Q5y QaJ.
Import Qxp Qwe QAj QatP.
Import QAw QaBX QiL QaE Qazx QawW QtD.
Import QZY Q5B Qa2Y Qa0n QzQ Qdh Qit Qc5 QqB.
Import QAH.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem live_replay_iteration_rows {F}(u v:state 64 F)tx floor log buf address prior count (initial:word 64) child warm_floor a b:
mapped u ->w2n tx+72<=w2n address ->w2n initial<=journal_capacity ->heap_ptr_at u warm_floor ->frame_record child ->
FLOOKUP(globals u)journal_key=Some(ValWord count) ->0<w2n count<=w2n initial ->
full_journal_directory u tx floor log buf address prior(w2n count) ->
journal_targets u log(w2n initial)(known_journal_table u tx address prior) ->child_access_rows u warm_floor child a b ->
(forall en hp outer rows,state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)u) ->
transaction_storage_directory u tx hp log buf outer rows ->table_address outer=address ->
(forall ptr,registered_storage_table rows ptr <->registered_storage_table prior ptr) ->
exists bs msg fence first owns,runtime_tables_owning en bs tx msg fence first owns /\
(forall r,List.In r rows ->forall c n,instance_segments r c n ->owns c n) /\
load_table(memory en)child 168=load_table(memory en)msg 152 /\load_table(memory en)child 176=load_table(memory en)msg 160) ->
evaluate(journal_body,u)=(None,v) ->child_access_rows v warm_floor child a b /\(forall x,w2n heap_limit<=w2n x ->memory v x=memory u x).
Proof.
intros Mu Ord Cap Floor Fr Count Range (hp & outer & rows & Registry & Grow & Id & Dir & Ptr & Keys & Inner) Hist Warm Sites Run.
pose proof Dir as(_ & _ & _ & _ & H & Fit & J & _ & (R & L & _) & _).
assert(At0:warm_floor=hp)by(unfold heap_ptr_at in Floor,H;rewrite H in Floor;injection Floor;auto).
assert(FloorLe:w2n warm_floor<=w2n hp)by(rewrite At0;lia).
pose proof(row_segments_below u hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(TxEnd:w2n tx+72<=w2n hp)by(rewrite <-Id in Ord;lia).
destruct(restore_physical_table_update u v log count(proj1 Mu)J Count(proj1 Range)Run)as(en & fin & out & T & K & Before & After & Branch).
pose proof(journal_targets_prefix u u log (w2n count)(w2n initial) _ Hist ltac:(lia) Cap ltac:(pose proof(w2n_lt hp);lia) (fun x _=>eq_refl))as Current.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Current _ Lt)as(tab & key & val & Tab0 & Key0 & Val0 & Allowed).
rewrite Tab0 in T;rewrite Key0 in K.
pose proof(decrement_keeps_directory u en tx hp log buf outer rows _ Dir TxEnd Before)as Den.
assert(Entry:preserves_rollback_records u en tx log).
{ intros x Cell;exact(f_equal(fun z:state 64 F=>memory z x)Before). }
assert(We:child_access_rows en warm_floor child a b)by exact(rollback_rows_same_heap u en warm_floor child a b(f_equal (@memory _ _)Before)(f_equal (@memaddrs _ _)Before)(f_equal (@be _ _)Before)Warm).
assert(Lift:(child_access_rows fin warm_floor child a b /\
(forall x,w2n heap_limit<=w2n x ->memory fin x=memory en x)) ->
child_access_rows v warm_floor child a b /\(forall x,w2n heap_limit<=w2n x ->memory v x=memory u x)).
{ intros(Rows & High);split.
- exact(rollback_rows_same_heap fin v warm_floor child a b (f_equal (@memory _ _)After)(f_equal (@memaddrs _ _)After)(f_equal (@be _ _)After)Rows).
- intros x Above;exact(eq_trans(f_equal(fun z:state 64 F=>memory z x)After)(eq_trans(High x Above)(f_equal(fun z:state 64 F=>memory z x)Before))). }
apply Lift.
destruct Branch as[(At & Del)|(At & SetRun & V)].
all:assert(Known:known_journal_table en tx(table_address outer)rows tab key);
[destruct Allowed as[(off & Ix & Slot)|[Eq|Reg]];
[left;exists off;split;[exact Ix|];
refine(restored_tx_slot u en tx log off tab _ _ _ Entry Slot);
[pose proof(w2n_lt address);lia|destruct Ix as[<-|[<-|[<-|[]]]];lia|exact(Qbs.reached_domain _ _ _ _ At)]
|right;left;congruence|right;right;exact(proj2(Registry tab)Reg)]|].
- destruct(Sites en hp outer rows Before Dir Id Registry)as(bs & msg & fence & first & owns & Group & Cov & Ac & St).
destruct(child_rows_journal_target en bs tx hp log buf outer rows msg fence first owns child warm_floor a b tab key Group Den Cov We Ac St Known)as(r & Eq & Ready & Aa & Ab).
apply(rollback_table_child_rows_framed en fin warm_floor hp child a b r out We Fr ltac:(lia)Ready Aa Ab (proj1(proj2(proj2(proj2(proj2 Den))))) Fit(path_mapped _ _ _ _ Mu At) ltac:(rewrite Eq;exact T)).
right;exact Del.
- destruct(Sites en hp outer rows Before Dir Id Registry)as(bs & msg & fence & first & owns & Group & Cov & Ac & St).
destruct(child_rows_journal_target en bs tx hp log buf outer rows msg fence first owns child warm_floor a b tab key Group Den Cov We Ac St Known)as(r & Eq & Ready & Aa & Ab).
apply(rollback_table_child_rows_framed en fin warm_floor hp child a b r out We Fr ltac:(lia)Ready Aa Ab (proj1(proj2(proj2(proj2(proj2 Den))))) Fit(path_mapped _ _ _ _ Mu At) ltac:(rewrite Eq;exact T)).
left;exists key,val;rewrite Val0 in V;auto.
Qed.

Lemma owning_same_frame {F}(x y:state 64 F)bs tx msg fence first owns i:
state_frame y=state_frame(set_global journal_key(ValWord i)x) ->
runtime_tables_owning x bs tx msg fence first owns ->runtime_tables_owning y bs tx msg fence first owns.
Proof.
intros Fr(hp & old & fresh & warm & H & A & Hi & B & T & Fm & M & End & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)Fr).
assert(Gl:forall k,k<>journal_key ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Ne;rewrite(f_equal(@globals 64 F)Fr:globals y=globals(set_global journal_key(ValWord i)x)).
cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;match goal with |-context[if ?c then _ else _]=>destruct c as[E|E] end;[congruence|reflexivity]. }
assert(Rows:forall base specs items,List.Forall2(represents_block_row x base)specs items ->List.Forall2(represents_block_row y base)specs items).
{ intros base specs items All;induction All as[|spec r specs items ((Ma & Ce) & W) All IH];constructor;[|exact IH].
split;[split;[rewrite Dom;exact Ma|unfold gas_cell in *;rewrite Mem;exact Ce]|exact W]. }
exists hp,old,fresh,warm.
unfold heap_ptr_at in *.
split;[rewrite Gl by discriminate;exact H|].
split;[exact A|split;[exact Hi|split;[exact B|split;[exact T|split;[exact Fm|split;[exact M|split;[exact End|]]]]]]].
split;[rewrite Gl by discriminate;exact Bs|split;[rewrite Gl by discriminate;exact Ts|]].
split;[exact(Rows _ _ _ Bl)|split;[exact(Rows _ _ _ Tl)|split;[exact(Rows _ _ _ Wl)|split;[|exact(conj ND Bounds)]]]].
refine(runtime_group_data_frame x y hp hp _ _ Gr (N.le_refl _) Dom Byt _).
intros r b len a _ _ _;now rewrite Mem.
Qed.

 
Theorem live_replay_heads {F}(e last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor child:
let builder:=BuilderKeyBuffer buf in
mapped e ->caller_table_links e ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live e bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
frame_record child ->child_message_links e child msg ->nested_child_rows e child ->
witer QiL.journal_guard journal_body e last ->
nested_child_rows last child /\(forall x,w2n heap_limit<=w2n x ->memory last x=memory e x) /\
mapped last /\caller_table_links last /\child_message_links last child msg /\
rollback_live last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
Proof.
intros builder M Links Bounds Live Fc Ml (h0 & a & b & Room & Seed) W.
pose proof Live as(rn & prior & L & Rn & Cap & Dir & Hist & Rt & Own & Ext & Cv).
assert(Low:88<=w2n log /\88<=w2n tx /\w2n tx+72<=w2n address /\w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ destruct Bounds as(Before & After & Bo & Arr & _).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof Rt as(h2 & os2 & fs2 & ws2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bd).
pose proof(proj1(Bd _ _ Regs))as Lo.
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Rt as(h1 & os1 & fs1 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite <-Id;exact Slot]. }
repeat split;try assumption;lia. }
destruct Low as(LogLow & TxLow & Ord & Before & After & Regs).
assert(Heads:forall w,witer QiL.journal_guard journal_body e w ->
mapped w /\caller_table_links w /\(forall x,w2n heap_limit<=w2n x ->memory w x=memory e x) /\child_message_links w child msg /\
rollback_live w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first).
{ intros w Wi.
destruct(payment_restore_iterations e w bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds Live Wi)as(Mw & Lw & Pw & _ & Gw).
refine(conj Mw(conj Lw(conj(proj1 Pw)(conj(journal_message_links e w bs pl rows n bo arr tx log address builder msg fence first child Live Pw Gw Fc Ml) _)))).
exact(restore_head_live e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M TxLow Ord LogLow Cap Rn Dir Hist Regs Before After Rt Own Ext Cv Wi). }
assert(Rebase:forall w h,witer QiL.journal_guard journal_body e w ->child_access_rows w h child a b ->
exists top,heap_ptr_at w top /\child_access_rows w top child a b).
{ intros w h Wi R;destruct(Heads w Wi)as(_ & _ & _ & (Ac & St) & (_ & _ & Lw & _ & _ & _ & _ & Rw & _ & Ew & _)).
pose proof(own_inner_rows w bs pl rows n bo arr tx log builder msg fence first Lw Rw Ew)as G.
pose proof G as(top & _ & _ & _ & Ht & _);exists top;split;[exact Ht|].
exact(rebase_child_rows_to_runtime w bs tx top msg fence first _ child h a b G Ht R Ac St). }
assert(Rows:forall w,witer QiL.journal_guard journal_body e w ->exists h,child_access_rows w h child a b).
{ intros w Wi;induction Wi as[|w wv r u Wi IH G Nz Tick Step Flow];[exists h0;exact Seed|].
destruct IH as(h & R);destruct(Rebase w h Wi R)as(top & Ht & Rt0).
destruct(Heads w Wi)as(Mw & _ & _ & Lk & Lv).
assert(r=None)by(destruct Flow as[->| ->];[reflexivity|pose proof(byte_flow_sound journal_body eq_refl _ _ _ Step)as X;contradiction]);subst r.
destruct(rollback_live_frame w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Lv)as(count & pr & Lw & Cw & Capw & Dw & Hw & Rw & _ & Ew & Cvw).
destruct(journal_guard_live w wv G Nz)as(snap & value & _ & Found & Pos).
assert(value=count)by(change(FLOOKUP(globals(dec_clock w))journal_key=Some(ValWord value))in Found;rewrite Cw in Found;injection Found;auto);subst value.
exists top;refine(proj1(live_replay_iteration_rows (dec_clock w) u tx first log(n2w 0)address pr count count child top a b
Mw Ord Capw Ht Fc Cw _ Dw Hw (rollback_rows_same_heap w(dec_clock w)top child a b eq_refl eq_refl eq_refl Rt0) _ Step)).
- lia.
- intros en hp outer rws Fr Dn Id Reg.
pose proof(dir_ext_from_ext (dec_clock w) bs pl rows n bo arr tx log builder msg fence first(n2w 0)address pr Lw Ew Cvw)as Dx.
pose proof Dn as(_ & _ & _ & _ & Hn & _ & _ & _ & (_ & _ & Rk & _) & _).
pose proof(own_inner_rows (dec_clock w) bs pl rows n bo arr tx log builder msg fence first _ Rw (Dx hp outer rws Hn Id Reg Dn))as G2.
exists bs,msg,fence,first,(layout_regions(message_table_regions bs pl rows n bo arr tx log builder fence first)(List.filter(fun r=>bool_decide(table_bytes r=32))rws)).
split;[exact(owning_same_frame (dec_clock w) en bs tx msg fence first _ _ Fr G2)|split].
+ intros r I c k Seg;right;exists r;split;[|exact Seg].
apply filter_In;split;[exact I|apply bool_decide_spec;exact(proj1(proj1(proj2(Rk r I))))].
+ assert(Me:memory en=memory w)by exact(f_equal(@memory 64 F)Fr);rewrite Me;exact Lk. }
destruct(Rows last W)as(h & R);destruct(Heads last W)as(Ml' & Ll & High & Lk & Lv).
split;[exists h,a,b;split;[exact Room|exact R]|exact(conj High(conj Ml'(conj Ll(conj Lk Lv))))].
Qed.

Lemma live_replay_data_frame {F}(x y:state 64 F)child:state_frame y=state_frame x ->live_replay_data x child ->live_replay_data y child.
Proof.
intros E(bs & pl & rows & n & bo & arr & tx & log & buf & address & msg & fence & first & floor & Links & Bounds & Live & Fc & Ml).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj(caller_table_links_frame x y E Links)(conj Bounds(conj(rollback_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Live)
(conj Fc(child_message_links_frame x y child msg(f_equal(@memory 64 F)E)Ml))))).
Qed.
Theorem live_replay_keeps {F}(e last:state 64 F)child:
mapped e ->live_replay_data e child ->nested_child_rows e child ->witer QiL.journal_guard journal_body e last ->
nested_child_rows last child /\(forall x,w2n heap_limit<=w2n x ->memory last x=memory e x) /\live_replay_data last child.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & buf & address & msg & fence & first & floor & Links & Bounds & Live & Fc & Ml) Seed W.
destruct(live_replay_heads e last bs pl rows n bo arr tx log buf address msg fence first floor child M Links Bounds Live Fc Ml Seed W)as(R & High & _ & Ll & Lk & Lv).
split;[exact R|split;[exact High|]].
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;exact(conj Ll(conj Bounds(conj Lv(conj Fc Lk)))).
Qed.
End Qabc.

Module QaIK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qac QT QN Qgg Qau Qao Qd2 QaEL QaA Qcu QU QQ QaI QaC QZ Qaa QaK QhJ QXk Qpb Qet Qdd.
Open Scope N_scope.
Import Parameters.
Import QG Qh0 Qawc Qvg QiL QaB QeN Qbi QgK Qaj1 QgT QaCZ QazS Qak Qai QbJ Qab Qwo Qay Qio QQ.
Import lemmas.
Local Opaque evaluate guest_table.
Import QadY Qmz QgU Qat QaU Qaj.
Import QcA Qan QdM.
Lemma epilogue_restore_frame {F}(s t:state 64 F)(P:state 64 F->Prop) lower:
code s=guest_table ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall q args x body ls rt v z,reached QgU.epilogue_call s q x ->
calls_here q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->P call ->P z) ->
evaluate(QgU.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Hit:reached QgU.epilogue_call s(function_body guestFn_frame_epilogue)en).
{ eapply reached_child;[apply reached_root|apply called_run with (rt:=rt)].
exists vs;exact(conj Args(conj L(returned_discard_has_clock _ _ _ _ Run))). }
cbv[function_body guestFn_frame_epilogue body]in Body,Hit.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after _ _ _ _ _ (fun x y v H=>falls_through_sound p eq_refl x y _ H) Body)as(mid & Choose & End);
pose proof(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ en))as IfSite end.
assert(Final:state_frame(set_locals(locals s)z)=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;reflexivity. }
apply(Move mid _ Final).
assert(Pen:P en)by exact(Move s en eq_refl Ps).
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of IfSite with reached _ _ (If ?g ?a ?b) _=>
destruct(eval en g)as[[[w]| |]|]eqn:G in Choose;try discriminate Choose;
pose proof(branch_run g a b en w G)as Arm end.
destruct(negb _)in Choose,Arm.
- pose proof(reached_child _ _ _ _ _ _ IfSite Arm)as Site.
destruct(ordinary_call_exit _ _ _ _ _ Choose Logic.I)as(vs2 & p & locals2 & shape2 & value & out & Args2 & Lookup & E & _ & ->).
apply(Move out (set_locals(locals en)out) eq_refl).
refine(Restore _ _ en p locals2 shape2 value out Site (conj eq_refl eq_refl) _ E _ (Move en (set_locals locals2(dec_clock en)) eq_refl Pen)).
+ exists vs2;exact(conj Args2(conj Lookup(returned_discard_has_clock _ _ _ _ Choose))).
+ pose proof(evaluate_clock _ _ _ _ End)as ClockEnd;cbn[set_locals clock]in Cut,ClockEnd|-*;lia.
- rewrite evaluate_eqn in Choose;injection Choose as <-;exact Pen.
Qed.
End QaIK.

Module QcQH.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qae.
Import QY QN QoG QoW Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qb2 Qad.
Import QAZ Qam Qrt.
Import Qy5.
Import Qwe.
 
Lemma storage_only {F}(s:state 64 F) tx hp log buf outer rows:
let xs:=List.filter(fun r=>bool_decide(table_bytes r=32))rows in
transaction_storage_directory s tx hp log buf outer rows ->
transaction_storage_directory s tx hp log buf outer xs /\
(forall ptr,registered_storage_table xs ptr <->registered_storage_table rows ptr).
Proof.
intros xs (Ts & Slot & Base & Al & H & Max & J & Cap & (Ro & Lo & Items & Ne) & ns & next & N1 & N2 & Own).
assert(Sub:forall r,List.In r xs ->List.In r rows)by(intros r I;exact(proj1(proj1(filter_In _ _ _)I))).
assert(Eq:forall ptr,registered_storage_table xs ptr <->registered_storage_table rows ptr).
{ intro ptr;split;intros(r & I & E & Size);exists r;split;auto.
apply filter_In;split;[exact I|apply bool_decide_spec;exact Size]. }
split;[|exact Eq].
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj Cap _)))))))).
split.
- split;[exact Ro|split;[exact Lo|split]].
+ intros r I;exact(Items r(Sub r I)).
+ intros r q I K;exact(Ne r q(Sub r I)(Sub q K)).
- exists ns,next;split;[exact N1|split;[exact N2|]].
intros i v A B C;exact(proj2(Eq v)(Own i v A B C)).
Qed.

Theorem cold_journal_frame {F}(s t:state 64 F)tx floor log buf address prior count hp stop:
full_journal_directory s tx floor log buf address prior count ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall i off,w2n i<count ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off) ->
(forall r,truncate_row s hp r ->
(gas_cell s tx 32=Word(table_address r) \/ registered_storage_table prior(table_address r)) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
full_journal_directory t tx floor log buf address prior count.
Proof.
intros(h & outer & rows & Reg & Grow & Id & Dir & Ptr & Keys & Inner) H Pt At Span Tx Dom Byte Names TxK Jc Rows.
pose proof Dir as(_ & (_ & Slot) & _ & Al & P & Lim & _ & _ & (R & _ & Items & _) & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(storage_only s tx hp log buf outer rows Dir)as(D & Eq).
set(xs:=List.filter(fun r=>bool_decide(table_bytes r=32))rows)in *.
assert(Key:forall r,retained_journal_keys s log count hp r ->retained_journal_keys t log count stop r).
{ intros r;apply(retained_keys_transport s t log count count hp stop r r(N.le_refl _)eq_refl).
- intros i o Lt [->| ->];apply Jc;lia.
- intros k (endp & A & B & C & Dk & E);exists endp;refine(conj A(conj B(conj C(conj _ E))));lia. }
exists stop,outer,xs;split;[intro p;rewrite Eq;apply Reg|split;[lia|split;[exact Id|split;[|split]]]].
- refine(transaction_storage_directory_frame s t tx hp stop log buf outer xs D Tx Pt At Span Names Dom Byte _).
intros b len a [(-> & ->)|[Seg|(r & I & Seg)]] A.
+ exact(TxK a A).
+ exact(Rows outer R(or_introl Slot)b len a Seg A).
+ apply filter_In in I as(I & Size);apply bool_decide_spec in Size.
refine(Rows r(proj1(Items r I))_ b len a Seg A).
right;apply(proj1(Reg _));exists r;auto.
- intros i Lt S Nonzero;rewrite(Jc i 0 Lt ltac:(lia))in S;rewrite(Jc i 16 Lt ltac:(lia))in Nonzero.
destruct(Ptr i Lt S Nonzero)as(p & P & RegP);exists p;split;[now rewrite(Jc i 24 Lt ltac:(lia))|exact(proj2(Eq p)RegP)].
- split;[exact(Key outer Keys)|intros r I].
apply filter_In in I as(I & _);destruct(Inner r I)as(L & K);exact(conj L(Key r K)).
Qed.
End QcQH.

Module QpJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qam QY QT.
Open Scope N_scope.
Import QEe.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QbL.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QiL QaE QoG.
Import Qre Qbe QaGY.
Import QcQH QFE Qv6 Qdh Qb2 QZ.
Import Qahd QoW Qwe Qxp QwI QaH.
Definition floored_rows {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:=
exists prior,(
exists rn,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=journal_capacity /\
full_journal_directory x tx floor log kbuf address prior(w2n rn) /\
journal_targets x log(w2n rn)(known_journal_table x tx address prior) /\
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first /\owner_hist x tx log /\
inner_extended x bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p)) /\pointer_floor lo prior.

 
Theorem cold_rows_preserved {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall a,contained_word log journal_bytes a ->memory t a=memory s a) ->
(inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
forall r,List.In r(L++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior & (rn & N & Cap & Dir & Hist & _ & OH & Ext & Cv) & Floor)
Lay New Grow After Dom Byte Keys TxK Keep Frame.
pose proof Lay as(H & _ & _ & _ & TX & FM & MF & FH & _ & _ & _ & Tx & _ & Gr & _).
pose proof New as(Pt & At & Max & _).
pose proof(w2n_lt hp)as Top.
destruct(Frame Ext)as(Et & Row).
assert(Txc:forall i,i+8<=72 ->gas_cell t tx i=gas_cell s tx i).
{ intros i I;unfold gas_cell;apply TxK;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt O;destruct(journal_slot_range log i ltac:(lia)ltac:(lia))as(P & Q).
unfold gas_cell;apply Keep.
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Member:forall off r,List.In off [16;32;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s hp r ->List.In r fresh).
{ intros off r I Slot R.
destruct(journal_mutable_spec off I)as(spec & Tin & _ & Eq);subst off.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & q & post & E & ((_ & Sl) & _)).
assert(Iq:List.In q fresh)by(rewrite E;apply in_elt).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Gr q
(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))(proj1 R));congruence).
congruence. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj (ex_intro _ stop(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm New))))(conj _(conj Et Cv))))))).
- refine(cold_journal_frame s t tx floor log kbuf address prior (w2n rn) hp stop Dir H Pt At (conj Grow Max) ltac:(lia) Dom Byte _ TxK Jc _).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ intros r R Hit;apply(Row r);apply in_or_app.
destruct Hit as[Slot|Reg];[right;exact(Member 32 r ltac:(cbn;auto) Slot R)|left].
destruct(Cv _ Reg)as(q & I & E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(reusable_address_unique s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab & key & val & A & B & C & Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off & I & Addr & Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(owner_hist_keep_c s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+ intros off r I Slot R;apply(Row r);apply in_or_app;right;exact(Member off r ltac:(cbn in I|-*;tauto) Slot R).
+ exact Txc.
+ intros i off Lt [->| ->];apply Jc;lia.
Qed.

Theorem floored_cold_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall a,contained_word log journal_bytes a ->memory t a=memory s a) ->
(inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
forall r,List.In r(L++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Rows Lay New Grow After Dom Byte Keys TxK Keep Frame.
destruct(cold_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay New Grow After Dom Byte Keys TxK Keep Frame)as(prior & (rn & State) & Floor).
exists prior;split;[exists rn,L;exact State|exact Floor].
Qed.
End QpJ.

Module QbiE.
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



Import Qaw Qbj QaC5 Qa3 Qby Qas Qdq QhT QjV Qb8 QY Qde QbU Qdh QQ Qa9 Qa2 Qbd QbL QLT Qbh QaH Qr2 Qam Qar Qtd Qad QaX Qbe QaS QbV Qae.
Open Scope N_scope.
Theorem key_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top os fs:
mapped s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])os ->
(forall a,w2n log<=w2n a ->w2n a+8<=ceiling ->memory t a=memory s a) ->
w2n tx+72<=ceiling ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s hp r) ->
(forall r,List.In r(os++fs) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte DirLo IxLo TxLo BlockWord Write TxLow Bl Tr Ready0 RowWords.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(old=os).
{ apply(reusable_rows_unique s hp hp bs _ old os B Bl);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Ready0;apply in_or_app;now left]. }
assert(fresh=fs).
{ apply(reusable_rows_unique s hp hp tx _ fresh fs T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Ready0;apply in_or_app;now right]. }
subst os fs.
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof(proj1 Reads b len Piece).
pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len Piece).
apply Write;lia. }
assert(Ix:instance_ready t top index).
{ pose proof(proj2 Reads index Name Ready)as Cap.
destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];pose proof(Cap b len Seg);destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+ exact BlockWord.
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(catalog_reads_before_frame s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.

Import lemmas.
Import panLang.
Import Parameters.


 
Theorem beacon_post_transfer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
(forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
runtime_lookup_layout t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first top old fresh warm ->
(forall r b len a,List.In r((old++fresh)++warm) ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M (Rt & Cat & P & h & st & H & Nx & Rst & Upper) Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early Post LK.
pose proof Post as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bt & Tt & Wt & _).
pose proof Lay as(Hs & AlL & LimL & BsTx & TxEnd & FM & MF & FH & _ & _ & L1 & L2 & L3 & GrL & _).
assert(RL:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 GrL r I))).
split.
- destruct Rt as(h0 & o & f & w & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & O1 & F1 & W1 & G1 & U & Bounds).
assert(h0=hp)by(unfold heap_ptr_at in Ptr,Hs;rewrite Hs in Ptr;now injection Ptr);subst h0.
assert(RC:forall r,List.In r((o++f)++w) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 G1 r I))).
assert(E1:old=o)by(apply(reusable_rows_unique s hp hp bs _ old o L1 O1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;left;exact I).
assert(E2:fresh=f)by(apply(reusable_rows_unique s hp hp tx _ fresh f L2 F1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;right;exact I).
assert(E3:warm=w)by(apply(reusable_rows_unique s hp hp msg _ warm w L3 W1);intros r I;[apply RL|apply RC];apply in_or_app;right;exact I).
subst o f w.
exists top,old,fresh,warm.
refine(conj Hst(conj Al(conj (proj2 Span)(conj BsTx(conj TxEnd(conj FM(conj MF(conj (N.le_trans _ _ _ FH (proj1 Span)) _)))))))).
destruct Post as(_ & _ & _ & _ & _ & _ & _ & _ & BG' & TG' & _).
refine(conj BG'(conj TG'(conj Bt(conj Tt(conj Wt(conj _ (conj U _))))))).
+ exact(runtime_group_data_frame s t hp top _ _ G1 (proj1 Span) Dom Be LK).
+ intros b len O;specialize(Bounds b len O);lia.
- assert(Ready:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r)
by(intros r I;apply RL;apply in_or_app;now left).
split.
+ apply(key_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst
(proj1 Span) ltac:(lia) BsTx Ac (Names false) Dom Be DirLo IxLo TxLo Bt Early TxEnd L1 L2 Ready).
intros r I b len a Seg C;exact(LK r b len a (in_or_app _ _ _(or_introl I)) Seg C).
+ assert(h=hp)by(unfold heap_ptr_at in H,Hs;rewrite Hs in H;now injection H);subst h.
pose proof(proj1(P hp old fresh st Hs L1 L2 Ready Nx Rst))as Start.
assert(RstV:instance_ready t top st).
{ destruct Rst as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st)_ Live(proj1 Span) W eq_refl Dom Be).
intros b len a Seg C;destruct(instance_span s hp st b len (conj L(conj W(conj Wide Live)))Seg);specialize(Upper b len Seg);unfold contained_word in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
destruct Post
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bv & Tv & _ & Gr & _).
assert(Rv:forall r,List.In r(old++fresh) ->reusable_instance_ready t top r)
by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))).
assert(old'=old)by(apply(reusable_rows_unique t hp' top bs _ old' old B' Bv);intros r I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(reusable_rows_unique t hp' top tx _ fresh' fresh T' Tv);intros r I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.

Theorem beacon_key_transfer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
(forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M Pair Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early LK.
refine(beacon_post_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm
M Pair Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early _ _).
- exact(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log _ msg fence first hp top old fresh warm Lay Hst Al Span BG TG Dom Be LK).
- intros r b len a I Seg C;apply LK;right;right;right;exists r,b,len;auto.
Qed.

Lemma beacon_key_buffer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns (k:word 64) size:
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first ->
w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
w2n k+size<=w2n log ->(w2n k+size<=w2n bs \/w2n bs+80<=w2n k) ->
(exists b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len /\
w2n b<=w2n k /\w2n k+size<=w2n b+len) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n k)size ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M Pair (hp & old & fresh & warm & Lay) FL Arr Tx High Gap (b & len & R & Low & End) G D B W.
pose proof Lay as(H & A & Cap & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & Gr & _).
refine(beacon_key_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp old fresh warm
M Pair Lay _ A (conj(N.le_refl _)Cap) _ _ _ _ D B FL Arr Tx _ _).
- unfold heap_ptr_at;now rewrite G.
- now rewrite G.
- now rewrite G.
- now rewrite G.
- intros;now rewrite G.
- intros a Above _;apply W;lia.
- intros a [Bs|[T|[Msg|(r & c & l & I & Seg & Cell)]]];apply W;unfold contained_word in *;try lia.
pose proof(proj2(proj1 Gr r I)b len c l R Seg)as Apart;unfold segment_apart in Apart;lia.
Qed.
End QbiE.

Module QaPS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QY QT QFE Qv6 QpJ QcQH QZ QaE QoG QiL Qdh QbL Qam Qar Qb2.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).

 
Definition mutable_cells {F}(s t:state 64 F)tx hp:=
forall off r,List.In off [16;32;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s hp r ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.

Theorem query_rows_preserved {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old' fresh' warm' ->w2n hp<=w2n stop ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall a,contained_word log journal_bytes a ->memory t a=memory s a) ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L ->
mutable_cells s t tx hp ->
(forall r,List.In r L ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior & (rn & N & Cap & Dir & Hist & _ & OH & Ext & Cv) & Floor)
Lay New Grow After Dom Byte Keys TxK Keep Et Mutable Row.
pose proof Lay as(H & _ & _ & _ & TX & FM & MF & FH & _ & _ & _ & Tx & _ & Gr & _).
pose proof New as(Pt & At & Max & _).
pose proof(w2n_lt hp)as Top.
assert(Txc:forall i,i+8<=72 ->gas_cell t tx i=gas_cell s tx i).
{ intros i I;unfold gas_cell;apply TxK;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt O;destruct(journal_slot_range log i ltac:(lia)ltac:(lia))as(P & Q).
unfold gas_cell;apply Keep.
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj (ex_intro _ stop(ex_intro _ old'(ex_intro _ fresh'(ex_intro _ warm' New))))(conj _(conj Et Cv))))))).
- refine(cold_journal_frame s t tx floor log kbuf address prior (w2n rn) hp stop Dir H Pt At (conj Grow Max) ltac:(lia) Dom Byte _ TxK Jc _).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ intros r R [Slot|Reg];[exact(Mutable 32 r ltac:(cbn;auto) Slot R)|apply(Row r)].
destruct(Cv _ Reg)as(q & I & E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(reusable_address_unique s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab & key & val & A & B & C & Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off & I & Addr & Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(owner_hist_keep_c s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+ intros off r I Slot R;exact(Mutable off r ltac:(cbn in I|-*;tauto) Slot R).
+ exact Txc.
+ intros i off Lt [->| ->];apply Jc;lia.
Qed.
End QaPS.

Module QaH0.
Import Base.
Import words.
Import panSem.
Import Qv6 Qdh QaH Qaw Qbd Qbh Qar Qam QaX.
Open Scope N_scope.

Theorem runtime_group_row_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first hp group r b len:
reusable_instance_group s hp(message_table_regions bs pl rows n bo arr tx log builder fence first)group ->
List.In r group ->instance_segments r b len ->
w2n bs+80<=w2n b.
Proof.
intros Group Member Seg.
destruct(proj1 Group r Member)as((Base & _ & Stride & Ready) & Sep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready Base Stride b len Seg)as(Low & Width & End).
assert(Prefix:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(Sep (n2w 88) _ b len Prefix Seg)as Apart.
unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;lia.
Qed.

Theorem extended_row_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
List.In r(L++(old++fresh)++warm) ->instance_segments r b len ->
w2n bs+80<=w2n b.
Proof.
intros Layout Ext Member Seg.
destruct(Ext hp old fresh warm Layout)as(Group & _).
eapply runtime_group_row_above_block;[exact Group|exact Member|exact Seg].
Qed.

Import QHw QyD Qad Qae Qb2 QtD Qrt QY QaD QcF.

Theorem rollback_footprint_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs<=w2n log ->wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->
w2n bs<=w2n a.
Proof.
intros(hp & old & fresh & warm & Layout) Log Fp.
change(runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H & _ & _ & Bs & Tx & Fence & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct Fp as[B|[T|[M|[J|(r & b & len & Row & Seg & Cell)]]]];unfold contained_word in *;try lia.
assert(Bound:w2n bs<=w2n b);[|lia].
destruct Row as[(h & os & fs & ws & L & Lay & Ext & I)|[(h & off & Ptr & O & Field & Trunc)|(h & outer & peers & Dir & InRow)]].
- pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first h os fs ws L r b len Lay Ext I Seg);lia.
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len Group I Seg);lia.
- destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (Outer & Bound & Rows & _) & _).
assert(Head:w2n log<=w2n(table_address r) /\truncate_row s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R & _ & B & _);split;[lia|exact R]]. }
destruct Head as(B & ((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)).
destruct Lay as((K & Nend & Oend) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End QaH0.

Module Qbgy.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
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
Import QiN.
Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QqE.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

 
Theorem inner_union_step {F}(initial s en fin t:state 64 F) hp owns bs ts arr old o1 dst o2 src rv:
mapped initial ->reached QG.entry_call initial union_body en ->
state_frame en=state_frame s ->state_frame t=state_frame fin ->
has_word en(strlit "src")(table_address src) ->has_word en(strlit "dst")(table_address dst) ->
List.In src(old++o1++o2) ->table_bytes src=table_bytes dst ->instance_ready s hp dst ->
top_state s hp owns bs ts arr old(o1++dst::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
exists h a,w2n hp<=w2n h /\top_state t h owns bs ts arr old(o1++replace_arrays dst a::o2) /\
instance_ready t h(replace_arrays dst a) /\
forall b n x,other_segments owns(old++o1++o2)b n ->contained_word b n x ->memory t x=memory s x.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT) Eu.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Fen;exact H).
assert(ReadyDst:instance_ready en hp dst)by(change(instance_ready(state_frame en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:reusable_instance_group en hp owns(dst::rows)).
{ apply(reusable_rows_same_frame s en hp owns _ Fen);exact(group_same s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->apart_from(merge_gap bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->table_address dst<>table_address q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
assert(GB:forall b n,merge_gap bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold receipt_region_size;lia. }
destruct(union_keeps_gap initial en fin hp owns(merge_gap bs arr)dst rows src rv M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h & a & Hf & Af & Range & _ & ReadyNew & Grp2 & Gap2 & Frame).
assert(DomR:memaddrs t=memaddrs s).
{ change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Ft,<-Fen;change(memaddrs fin=memaddrs en).
exact(proj1(evaluate_invariants _ _ _ _ Eu)). }
assert(ByteR:be t=be s).
{ change(be(state_frame t)=be(state_frame s));rewrite Ft,<-Fen;change(be fin=be en).
exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Eu)))). }
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo & _ & Up).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(state_frame t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(union_body,en)(eq_trans(path_code _ _ (proj1 M) _ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(state_frame t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(run_keeps_key _ _ (proj1 union_keeps_records)(union_body,en)(path_code _ _ (proj1 M) _ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(others':=o1++replace_arrays dst a::o2).
assert(InEq2:forall x,List.In x(replace_arrays dst a::rows) <->List.In x(old++others')).
{ intros x;unfold rows,others';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:heap_ptr_at t h)by(change(heap_ptr_at(state_frame t)h);rewrite Ft;exact Hf).
assert(ReadyT:instance_ready t h(replace_arrays dst a))
by(change(instance_ready(state_frame t)h(replace_arrays dst a));rewrite Ft;exact ReadyNew).
exists h,a;split;[exact(proj1 Range)|split;[|split;[exact ReadyT|exact Keep]]].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(shape_rows s t bs _ old old);[|exact Bind|apply same_shape_refl].
intros spec I;split;[rewrite DomR;reflexivity|].
unfold gas_cell;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(block_record_offsets spec I)]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
assert(Cell:gas_cell t ts(record_offset spec)=Word(table_address q)).
{ unfold gas_cell in *;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(tx_record_offsets spec I)]. }
apply List.in_app_or in Iq;destruct Iq as[Iq|[<-|Iq]].
- exists q;split;[unfold others';apply List.in_or_app;left;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]].
- exists(replace_arrays dst a);split;[unfold others';apply List.in_or_app;right;left;reflexivity|].
split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]].
- exists q;split;[unfold others';apply List.in_or_app;right;right;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;assert(Rr:instance_ready s hp r)by exact(ReadyOld r I).
destruct Rr as(Base & W & Wide & Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(group_same t h owns _ _ InEq2);exact(reusable_rows_same_frame fin t h owns _ Ft Grp2)|].
split.
{ unfold others';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.
End Qbgy.

Module QatS.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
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
Import QiN.
Import Qki Qkj.
Import QY.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Import QqE Qdt QdA QaD Qaww Qkw Qfv QaU.
Open Scope N_scope.
Local Opaque guest_table guestAst.

 
Definition item_values {F}(s:state 64 F)(tab:word 64)(P:word 64->Prop):=
exists count order nodes,leaf_table_slot s tab 24 count /\leaf_table_slot s tab 48 order /\leaf_table_slot s tab 40 nodes /\
forall j,w2n j<w2n count ->exists i v,memory s(order_slot order j)=panSem.Word i /\
memory s(node_field_word nodes i(n2w 8))=panSem.Word v /\P v.

Local Abbreviation item_body := (function_body guestFn_htab_item).
Local Opaque evaluate.

Lemma loaded_word {F}(s:state 64 F) e p w v:eval s e=Some(ValWord p) ->memory s p=panSem.Word w ->
eval s(panLang.Load One e)=Some v ->v=ValWord w.
Proof.
intros A M L;cbn [eval] in L;rewrite A in L;cbn [ValWord mem_load mem_load_f is_wf_shape] in L.
destruct(classical_dec _) in L;[rewrite M in L;injection L as <-;reflexivity|discriminate L].
Qed.

Theorem item_tail_value {F} (s t:state 64 F) tab nodes ord index leaf w ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 48 ord ->
memory s(order_slot ord index)=Word leaf ->
memory s(node_field_word nodes leaf(n2w 8))=Word w ->
evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t) ->
exists key,ret=panSem.RStruct[ValWord(n2w 1);key;ValWord w].
Proof.
intros T I [ND NC] O Cell Val Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(vl & u & L & E & ->).
change(eval s(panLang.Load One item_leaf_address)=Some vl) in L.
pose proof(item_ordinal_read _ _ _ _ _ T I O Cell vl L) as ->.
destruct(returned_decl _ _ _ _ _ _ _ E) as(vs & u2 & S & E2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ E2) as(vk & u3 & K & E3 & ->).
destruct(returned_decl _ _ _ _ _ _ _ E3) as(v & u4 & V & R & ->).
set(a:=set_var(strlit "keyp")vk(set_var(strlit "stride")vs(set_var(strlit "leaf")(ValWord leaf)s))) in *.
assert(Ta:has_word a(strlit "t")tab) by(do 3(apply bind_other;[discriminate|]);exact T).
assert(La:has_word a(strlit "leaf")leaf) by(do 2(apply bind_other;[discriminate|]);apply bind_same).
assert(A:eval a(Op Add[table_arg 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)])
=Some(ValWord(node_field_word nodes leaf(n2w 8)))).
{ cbn [eval extra.OPT_MMAP];rewrite(header_read_at a tab 40 nodes Ta ND NC),La.
change(Some(ValWord(nodes+((leaf*n2w 32)+(n2w 8+n2w 0)))%w)=Some(ValWord(node_field_word nodes leaf(n2w 8)))).
rewrite(proj1 WORD_ADD_0);reflexivity. }
change(eval a(panLang.Load One(Op Add[table_arg 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)]))=Some v) in V.
pose proof(loaded_word a _ _ w v A Val V) as ->.
rewrite evaluate_eqn in R;cbn [evaluate_body eval extra.OPT_MMAP set_var set_locals locals] in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_) in R;[injection R as <- _|discriminate R].
eexists;reflexivity.
Qed.

 



Lemma item_values_frame {F}(s t:state 64 F) tab P:
memaddrs t=memaddrs s ->(forall a,memory t a=memory s a) ->item_values s tab P ->item_values t tab P.
Proof.
intros D Mem (count & order & nodes & (CD & CC) & (OD & OC) & (ND & NC) & Each).
exists count,order,nodes;unfold leaf_table_slot,gas_cell in *;rewrite D,!Mem.
split;[exact(conj CD CC)|split;[exact(conj OD OC)|split;[exact(conj ND NC)|]]].
intros j L;destruct(Each j L)as(i & v & A & B & Pv);exists i,v;rewrite !Mem;exact(conj A(conj B Pv)).
Qed.
End QatS.

Module Qa61.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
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
Import QiN.
Import Qki Qkj.
Import QY.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Import QqE Qdt QdA QaD Qaww Qkw Qfv QaU.
Open Scope N_scope.
Import QatS QbcW QzK Qax QakT.
Import QdL QsQ Qq5 QbH.
Local Opaque guest_table guestAst.

 
Definition storage_site_mark(p:prog 64):=match p with
|DecCall k _ f(Var Local o::_)_=>bool_decide(k=strlit "s")&&bool_decide(f=strlit "htab_item")&&bool_decide(o=strlit "outer")
|_=>false end.
Example storage_local_checks:
forallb(excluded_entry storage_site_mark merge_helper)(functions guestAst)=true /\
local_path_check(strlit "outer")merge_helper storage_loop=true /\local_path_check(strlit "bouter")merge_helper storage_loop=true /\
storage_site_mark storage_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example storage_body_iteration:storage_body=merge_iteration.
Proof. reflexivity. Qed.

Definition outer_arg:exp 64:=match after_direct_unions with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition bouter_arg:exp 64:=match dec_body after_direct_unions with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition cap_arg:exp 64:=match dec_body(dec_body after_direct_unions) with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition index_arg:exp 64:=match dec_body(dec_body(dec_body after_direct_unions)) with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Example storage_declarations:
after_direct_unions=Dec(strlit "outer")One outer_arg(Dec(strlit "bouter")One bouter_arg
(Dec(strlit "cap")One cap_arg(Dec(strlit "i")One index_arg storage_seq))) /\
outer_arg=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]) /\
bouter_arg=panLang.Load One(Op asm.Add[Var Global(strlit "bs");panLang.Const(n2w 32)]).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma storage_body_locals {F}(s4 s:state 64 F) k:
code s4=guest_table ->reached storage_loop s4 storage_body s ->k=strlit "outer" \/k=strlit "bouter" ->
FLOOKUP(locals s)k=FLOOKUP(locals s4)k.
Proof.
intros C R K;destruct storage_local_checks as(Closed & Lo & Lb & Mark).
destruct K as[-> | ->].
- exact(checked_local_at_site storage_site_mark merge_helper _ storage_loop s4 Closed C Lo storage_body s R Mark).
- exact(checked_local_at_site storage_site_mark merge_helper _ storage_loop s4 Closed C Lb storage_body s R Mark).
Qed.

 
Theorem storage_loop_located {F}(root:prog 64)(start y z:state 64 F)(P:panSem.v 64->panSem.v 64->state 64 F->Prop) ret:
code start=guest_table ->reached root start after_direct_unions y ->
(forall o b,eval y outer_arg=Some o ->eval y bouter_arg=Some b ->P o b(state_frame y) /\
forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->
FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->normal_control r ->
P o b(state_frame s) ->P o b(state_frame t)) ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->exists o b,P o b(state_frame z).
Proof.
intros C R Obl Run.
destruct storage_shapes as(_ & Sq & Sl & Se).
destruct storage_declarations as(S1 & _ & _).
rewrite S1 in R,Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R Run)as(v1 & l1 & O1 & _ & R1 & E1 & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R1 E1)as(v2 & l2 & O2 & _ & R2 & E2 & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R2 E2)as(v3 & l3 & _ & _ & R3 & E3 & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R3 E3)as(v4 & l4 & _ & _ & R4 & E4 & ->).
assert(Ob:eval y bouter_arg=Some v2)by(rewrite <-O2;reflexivity).
destruct(Obl v1 v2 O1 Ob)as(Py & Body).
set(s4:=set_var(strlit "i")v4(set_var(strlit "cap")v3(set_var(strlit "bouter")v2(set_var(strlit "outer")v1 y)))) in *.
assert(C4:code s4=guest_table)by exact(path_code _ _ C _ _ R4).
assert(Lo:FLOOKUP(locals s4)(strlit "outer")=Some v1)
by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb:FLOOKUP(locals s4)(strlit "bouter")=Some v2)
by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Sq in R4,E4.
assert(RL:reached root start storage_loop s4)by(eapply reached_child;[exact R4|apply seq_left_run]).
assert(Inner:normal_frame storage_loop s4(P v1 v2)storage_body).
{ intros s t r Rs E N Ps.
apply(Body s t r(reached_trans _ _ _ _ _ _ RL Rs));[| |exact E|exact N|exact Ps].
- rewrite(storage_body_locals s4 s _ C4 Rs(or_introl eq_refl));exact Lo.
- rewrite(storage_body_locals s4 s _ C4 Rs(or_intror eq_refl));exact Lb. }
pose proof(normal_frame_loop storage_loop s4(P v1 v2)storage_guard storage_body Inner)as LoopFrame;rewrite <-Sl in LoopFrame.
exists v1,v2.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite fix_clock_evaluate in E4.
destruct(evaluate(storage_loop,s4))as[[out|]u]eqn:Loop.
- injection E4 as -> <-.
change(P v1 v2(state_frame u));exact(LoopFrame _ _ _ (reached_root _ _) Loop Logic.I Py).
- pose proof(LoopFrame _ _ _ (reached_root _ _) Loop Logic.I Py)as Pu.
rewrite Se in E4;rewrite evaluate_eqn in E4;cbn[evaluate_body eval]in E4;injection E4 as _ <-.
exact Pu.
Qed.

Lemma state_cell_value {F}(s:state 64 F) g base w:
FLOOKUP(globals s)g=Some(ValWord base) ->
eval s(panLang.Load One(Op asm.Add[Var Global g;panLang.Const(n2w 32)]))=Some(ValWord w) ->gas_cell s base 32=panSem.Word w.
Proof.
intros G Read;apply(read_cell_word s(Op asm.Add[Var Global g;panLang.Const(n2w 32)])(base+n2w 32)%w w);[|exact Read].
cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(base+(n2w 32+n2w 0))%w)=Some(ValWord(base+n2w 32)%w));
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

 
End Qa61.

Module QaXC.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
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
Import QiN.
Import Qki Qkj.
Import QY.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Import QqE Qdt QdA QaD Qaww Qkw Qfv QaU.
Open Scope N_scope.
Import QatS Qa61 QakT Qaj6 QdL QeX QJ Qce Qac Qq5 Qaww.
Local Opaque guest_table guestAst evaluate.

Example item_read_only:read_only no_reads(function_body guestFn_htab_item)=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma item_result {F}(s t:state 64 F) tab index P ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->item_values s tab P ->
evaluate(function_body guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/exists key w,ret=panSem.RStruct[ValWord(n2w 1);key;ValWord w] /\P w.
Proof.
intros T I (count & order & nodes & C & O & N & Each) Run.
destruct(item_return_cases s t tab index count _ T I C Run)as[Empty|(Lt & Tail)];[left;exact Empty|right].
destruct(Each index Lt)as(leaf & w & Cell & Val & Pw).
destruct(item_tail_value s t tab nodes order index leaf w _ T I N O Cell Val Tail)as(k & ->).
exists k,w;split;[reflexivity|exact Pw].
Qed.

 



Lemma tail_cases {F}(u z:state 64 F) r:
evaluate(merge_item_tail,u)=(r,z) ->normal_control r ->
state_frame z=state_frame u \/
exists w r1 z1,eval u merge_item_guard=Some(ValWord w) /\w<>n2w 0 /\
evaluate(get_outer_entry,u)=(r1,z1) /\normal_control r1 /\state_frame z=state_frame z1.
Proof.
intros E N;unfold merge_item_tail in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If merge_item_guard get_outer_entry Skip,u))as[r0 m]eqn:B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval u merge_item_guard)as[[[w]| | ]|]eqn:G;
try solve[injection B as <- <-;injection E as <- <-;exact(False_ind _ N)].
destruct(negb _)eqn:Z.
- apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
right;exists w.
destruct r0 as[r0|].
+ injection E as E1 E2;subst r z;exists(Some r0),m;split;[reflexivity|split;[exact Nz|split;[exact B|split;[exact N|reflexivity]]]].
+ exists None,m;split;[reflexivity|split;[exact Nz|split;[exact B|split;[exact Logic.I|]]]].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals m)(strlit "i"))as[[[iw]| | ]|];cbn in E;try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[reflexivity|exact(False_ind _ N)].
- left;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;injection B as <- <-.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals u)(strlit "i"))as[[[iw]| | ]|];cbn in E;try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[reflexivity|exact(False_ind _ N)].
Qed.




Lemma one_nonzero:@n2w 64(1)<>n2w 0.
Proof. intro X;pose proof(f_equal w2n X)as Y;vm_compute in Y;discriminate Y. Qed.

 
End QaXC.

Module Qaeu.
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
Import Qajr QagT Qbw Qa2 Qbj QaX Qar QaH Qbh Qeh Qbx QaD Qae QT QU QQ QN Qga Q7l Qac QaJ Qan QaS QJ Qam QZ Qad Qaf Qaa.

Import Qanh QVt Qvq Qdj Qg9.
Import Qat6 Qaj6 QaeD.
Import QUH QOl QuV.
Import QqW Qq5 Qa7 QgO QarH.
Import Permutation.
Import QarI QakT Qdt QdA.
Import Qac8 Qal0 Qeh QcF QY.
Import lemmas.
Import QatS Qa61 QaXC.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma item_values_segment_frame {F}(s t:state 64 F)hp r P:
item_values s(table_address r)P ->reusable_instance_ready t hp r ->memaddrs t=memaddrs s ->
(forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
item_values t(table_address r)P.
Proof.
intros(count & order & nodes & C & O & N & Each)(Base & W & Wide & Rep) Dom Keep.
set(a:=table_arrays_at r)in *;set(cap:=array_capacity a)in *.
pose proof(reusable_table_contents_segments t hp _ _ _ _ Rep Base Wide)as Bounds.
destruct Rep as(Min & _ & _ & _ & End & pos & next & live & slots & Lay & _ & _ & _ & Next & Live & Shape).
destruct Lay as((Head & NodeEnd & OrderEnd) & _ & _ & Pc & _ & _ & _ & _ & Nd & Count & Ord).
assert(Slot:forall off v,off<=48 ->leaf_table_slot s(table_address r)off v ->leaf_table_slot t(table_address r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite <-V;apply(Keep(table_address r)88);[left;auto|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Slot 24 _ ltac:(lia) C)as Ct;pose proof(Slot 48 _ ltac:(lia) O)as Ot;pose proof(Slot 40 _ ltac:(lia) N)as Nt.
pose proof(proj2 Count)as Eq;rewrite(proj2 Ct)in Eq;injection Eq as ->.
pose proof(proj2 Ord)as Eq;rewrite(proj2 Ot)in Eq;injection Eq as ->.
pose proof(proj2 Nd)as Eq;rewrite(proj2 Nt)in Eq;injection Eq as ->.
exists pos,(array_order a),(array_nodes a);split;[exact Ct|split;[exact Ot|split;[exact Nt|]]].
intros j I.
destruct Shape as[(Empty & _)|(_ & root & tag & Index & _)];[rewrite Empty in I;change(w2n j<0)in I;lia|].
destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & Rows);destruct(Rows j I)as(i & Select & L).
specialize(Live i L);fold a cap in End,NodeEnd,OrderEnd,Pc,Next.
destruct(Each j I)as(i0 & v & Get & Val & Pv).
assert(OrdKeep:memory t(order_slot(array_order a)j)=memory s(order_slot(array_order a)j)).
{ apply(Keep(array_order a)((cap+1)*8));[right;right;right;auto|].
unfold contained_word,order_slot;fold a;rewrite <-(n2w_w2n j)at 1 2;rewrite !word_mul_n2w,!frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite OrdKeep,Get in Select;injection Select as <-.
exists i0,v;split;[rewrite OrdKeep;exact Get|split;[|exact Pv]].
rewrite <-Val;apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold contained_word;fold a;rewrite(bounded_node_field _ _ _ cap)by(change(w2n(n2w 8:word 64))with 8 || idtac;pose proof(w2n_lt hp);lia).
change(w2n(n2w 8:word 64))with 8;lia.
Qed.

Import Qj4 QkQ Qe9 QwK QcV.
Import Qlz Qau4 Qcg.
Import Qaww Qvq QakT Qaj6 QeX QdL Qce Qac Qq5 QqE.

 
Lemma item_result_key {F}(s t:state 64 F) tab index keys stride P ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
leaf_table_slot s tab 32 keys ->leaf_table_slot s tab 8 stride ->item_values s tab P ->
evaluate(function_body guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/exists key w,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord w] /\P w /\indexed_row_key s tab key.
Proof.
intros T I K S (count & order & nodes & C & O & N & Each) Run.
destruct(item_return_cases s t tab index count _ T I C Run)as[Empty|(Lt & Tail)];[left;exact Empty|right].
destruct(Each index Lt)as(leaf & w & Cell & Val & Pw).
destruct(item_tail_value s t tab nodes order index leaf w ret T I N O Cell Val Tail)as(k & ->).
destruct(item_tail_key s t tab keys stride order index leaf _ T I K S O Cell Tail)as(v & Ev).
injection Ev as -> _.
exists(keys+leaf*stride)%w,w;split;[reflexivity|split;[exact Pw|]].
exists index,count,keys,stride,order,leaf;auto 8.
Qed.

 
Lemma owned_outer_values {F}(s:state 64 F)hp r P:
instance_ready s hp r ->owned_terminal_table s(table_address r)(n2w(table_bytes r)*n2w 8)%w P ->
outer_values s(table_address r)P.
Proof.
intros(_ & _ & _ & Cont)(nodes & next' & N40 & N64 & Alloc).
destruct Cont as(_ & _ & _ & _ & _ & [(_ & _ & Empty)|(pos & next & RR & _)]);[left;exact Empty|right].
pose proof RR as((Lay & Head) & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _).
destruct(Head 64 next(or_intror(or_introl eq_refl)))as(_ & Nx).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as <-.
pose proof(proj2 N64)as E;rewrite Nx in E;injection E as <-.
apply(routed_terminal_values _ _ _ _ _ _ _ _ _ _ P RR).
rewrite <-word_mul_n2w;exact Alloc.
Qed.

 
Definition inner_member(others:list table_instance)(v:word 64):=
exists q,List.In q others /\Qar.table_address q=v /\table_bytes q=32.
Definition resident_member {F}(s:state 64 F)hp(others:list table_instance)(v:word 64):=
exists q,List.In q others /\Qar.table_address q=v /\table_bytes q=32 /\instance_ready s hp q.
Definition typed_inv {F} owns bs ts arr(o b:panSem.v 64)(s:state 64 F):=
exists h old others(Src:word 64->Prop) bw ow,top_state s h owns bs ts arr old others /\
b=ValWord bw /\gas_cell s bs 32=panSem.Word bw /\o=ValWord ow /\gas_cell s ts 32=panSem.Word ow /\
(forall v,Src v ->inner_member others v /\v<>ow) /\
owned_terminal_table s bw(n2w 20*n2w 8)%w(fun v=>resident_member s h others v /\~Src v /\v<>ow) /\
item_values s ow Src /\(forall r,List.In r old ->table_address r=bw ->linked_or_empty s r).
Definition typed_frame_inv {F} owns bs ts arr o b(s:state 64 F):=exists x,state_frame x=state_frame s /\typed_inv owns bs ts arr o b x.

Lemma typed_frame_closed {F} owns bs ts arr o b(s t:state 64 F):
state_frame t=state_frame s ->typed_frame_inv owns bs ts arr o b(state_frame s) ->typed_frame_inv owns bs ts arr o b(state_frame t).
Proof. intros E(x & Fx & I);exists x;split;[rewrite E;exact Fx|exact I]. Qed.

 
Definition typed_arm_inv {F} owns bs ts arr(o b:panSem.v 64)(key src:word 64)(s:state 64 F):=
exists x h old others(Src:word 64->Prop) bw ow,state_frame x=state_frame s /\top_state x h owns bs ts arr old others /\
b=ValWord bw /\gas_cell x bs 32=panSem.Word bw /\o=ValWord ow /\gas_cell x ts 32=panSem.Word ow /\
(forall v,Src v ->inner_member others v /\v<>ow) /\
owned_terminal_table x bw(n2w 20*n2w 8)%w(fun v=>resident_member x h others v /\~Src v /\v<>ow) /\
item_values x ow Src /\(forall r,List.In r old ->table_address r=bw ->linked_or_empty x r) /\
Src src /\indexed_row_key x ow key.

Lemma ready_key_slots {F}(s:state 64 F)hp r:
reusable_instance_ready s hp r ->
exists keys stride,leaf_table_slot s(table_address r)32 keys /\leaf_table_slot s(table_address r)8 stride.
Proof.
intros(_ & _ & _ & Rep);destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & S8 & S32 & _ & _ & _);do 2 eexists;exact(conj S32 S8).
Qed.

 
Lemma tx_outer_member {F}(s:state 64 F)h owns bs ts arr old others ow:
top_state s h owns bs ts arr old others ->gas_cell s ts 32=panSem.Word ow ->
exists q,List.In q others /\table_address q=ow /\reusable_instance_ready s h q.
Proof.
intros T Cell;destruct T as(_ & _ & _ & _ & _ & _ & Tx & _ & (Items & _) & _).
destruct(Tx(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(q & In & ((_ & Slot) & _)).
exists q;split;[exact In|split].
- cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
- exact(proj1(Items q(List.in_or_app _ _ _(or_intror In)))).
Qed.

Lemma frame_memory {F}(x y:state 64 F):state_frame x=state_frame y ->memaddrs y=memaddrs x /\forall a,memory y a=memory x a.
Proof. intros E;split;[exact(eq_sym(f_equal(@memaddrs 64 F)E))|intros a;exact(eq_sym(f_equal(fun st=>memory st a)E))]. Qed.

Lemma slot_same {F}(x y:state 64 F) tab off v:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->leaf_table_slot x tab off v ->leaf_table_slot y tab off v.
Proof. intros D M[A C];split;[rewrite D;exact A|unfold gas_cell in *;rewrite M;exact C]. Qed.

Lemma row_key_same {F}(x y:state 64 F) tab key:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->indexed_row_key x tab key ->indexed_row_key y tab key.
Proof.
intros D M(i & count & keys & stride & ord & leaf & C & L & K & S & O & Cell & E).
exists i,count,keys,stride,ord,leaf;split;[exact(slot_same x y _ _ _ D M C)|split;[exact L|split;[exact(slot_same x y _ _ _ D M K)|
split;[exact(slot_same x y _ _ _ D M S)|split;[exact(slot_same x y _ _ _ D M O)|split;[rewrite M;exact Cell|exact E]]]]]].
Qed.

 
Theorem typed_iteration_to_lookup {F}(root:prog 64)(start:state 64 F) owns bs ts arr o b:
code start=guest_table ->
(forall u v r flag key src,reached root start get_outer_entry u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(get_outer_entry,u)=(r,v) ->normal_control r ->
typed_arm_inv owns bs ts arr o b key src(state_frame u) ->typed_frame_inv owns bs ts arr o b(state_frame v)) ->
forall s t r,reached root start storage_body s ->
FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->
evaluate(storage_body,s)=(r,t) ->normal_control r ->
typed_frame_inv owns bs ts arr o b(state_frame s) ->typed_frame_inv owns bs ts arr o b(state_frame t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv.
rewrite storage_body_iteration in R,E.
pose proof(path_code _ _ C0 _ _ R)as C.
unfold merge_iteration in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(merge_item_arguments s pc ls sh C Entry)as(-> & aw & idx & Ho & Lt & Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(function_body guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(merge_item_tail,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Same:state_frame u0=state_frame en)
by exact(read_only_observation(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))
_ QaXC.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in *.
assert(Fu:state_frame u=state_frame s)by(change(state_frame u0=state_frame s);rewrite Same;reflexivity).
assert(Ru:reached root start merge_item_tail u)
by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',state_frame z'=state_frame u ->typed_frame_inv owns bs ts arr o b(state_frame z')).
{ intros z' Fz;apply(typed_frame_closed _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
destruct(tail_cases u z r' Tail N)as[Fz|(w & r1 & z1 & G & Nz & Arm1 & N1 & Fz)];
[change(typed_frame_inv owns bs ts arr o b(state_frame z));exact(Back z Fz)|].
destruct Inv as(x0 & Fx & h & old & others & Src & bw & ow & Tx & Eb & Cb & Eo & Co & SrcP & Ov & Iv & Lnk).
assert(Ea:aw=ow)by(unfold has_word in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(frame_memory x0 en(eq_trans Fx eq_refl))as(Dm & Mm).
destruct(tx_outer_member x0 h owns bs ts arr old others ow Tx Co)as(q & _ & Aq & Rq).
destruct(ready_key_slots x0 h q Rq)as(keys & stride & K & S);rewrite Aq in K,S.
assert(Ien:item_values en ow Src)by exact(item_values_frame x0 en ow Src Dm Mm Iv).
destruct(item_result_key en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)
as[->|(key & src & -> & Psrc & Krow)].
- exfalso;apply Nz;cbn[merge_item_guard eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as <-;reflexivity.
- assert(Rg:reached root start get_outer_entry u).
{ assert(Hb:bool_decide(w=n2w 0)=false)
by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))
(branch_run _ get_outer_entry panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)
by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(typed_frame_inv owns bs ts arr o b(state_frame z));rewrite Fz.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |
exact QaXC.one_nonzero|exact Arm1|exact N1|].
+ cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(frame_memory en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx & Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(row_key_same en x0 _ _ Dx Mx Krow)].
Qed.

 
Lemma linked_segment_frame {F}(s t:state 64 F)hp r:
instance_ready s hp r ->linked_or_empty s r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->linked_or_empty t r.
Proof.
intros(Base & W & Wide & Cont)L Dom Byte Keep.
destruct Cont as(Min & Ak & An & Ao & End & Shape).
assert(Head:w2n(table_address r)+88<=w2n(array_nodes(table_arrays_at r))).
{ destruct Shape as[(Lay & _ & _)|(pos' & next' & ((Lay & _) & _) & _)];exact(proj1(proj1 Lay)). }
destruct L as[Empty|(pos & next & live & tag & slots & root & P & Lr)].
- left;unfold root_known_empty,gas_cell in *;rewrite <-Empty;apply(Keep(table_address r)88);[left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
- right;exists pos,next,live,tag,slots,root;split;[exact P|].
exact(linked_row_frame s t r pos next live tag slots root Ak W Dom Byte Keep Lr).
Qed.
End Qaeu.

Module Q9o.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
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
Import QiN.
Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QqE Qbgy Qa61 QaXC Qaeu QatS.
Import QakT Qaj6 QUH QO1 Qqv Qq5 QeX Qbp Qanh Qajr QCE.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).




Lemma get_arguments {F}(x:state 64 F) body ls rt:
code x=guest_table ->QJ.entry_call x(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]body ls rt ->
body=get_body /\exists bw key,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord bw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord key) /\
FLOOKUP ls(strlit "t")=Some(ValWord bw) /\FLOOKUP ls(strlit "key")=Some(ValWord key).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,get_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _ [_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[bw ->]end.
match goal with H:snd (_,One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[key ->]end.
split;[reflexivity|exists bw,key;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.

Import Qj4 QkQ Qe9 QwK QcV Qba QdA Qad QcF.

 
Lemma owned_terminal_segment_frame {F}(s t:state 64 F)hp r bits P:
instance_ready s hp r ->owned_terminal_table s(table_address r)bits P ->memaddrs t=memaddrs s ->
(forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
owned_terminal_table t(table_address r)bits P.
Proof.
intros(Base & W & Wide & Cont)(nodes & nx & N40 & N64 & Alloc) Dom Keep.
set(a:=table_arrays_at r)in *;set(cap:=array_capacity a)in *.
destruct Cont as(Min & Ak & An & Ao & End & Shape).
assert(Ranges:array_ranges(table_address r)(array_nodes a)(array_order a)cap /\
exists next,node_header s(table_address r)(n2w 0)next cap(table_stride r) /\w2n next<=cap+1 /\
leaf_table_slot s(table_address r)40(array_nodes a)).
{ destruct Shape as[(Lay & Hd & _)|(pos & next & ((Lay & Hd) & _) & Nx & _)].
- split;[exact(proj1 Lay)|exists(n2w 1);split;[exact Hd|split;[change(w2n(n2w 1:word 64))with 1;lia|]]].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _);exact Ns.
- split;[exact(proj1 Lay)|exists next;split;[exact Hd|split;[lia|]]].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _);exact Ns. }
destruct Ranges as((Head & NodeEnd & OrderEnd) & next & Hd & Nx & Ns).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as <-.
destruct(Hd 64 next(or_intror(or_introl eq_refl)))as(_ & Next).
pose proof(proj2 N64)as E;rewrite Next in E;injection E as <-.
assert(Slot:forall off v,off+8<=88 ->leaf_table_slot s(table_address r)off v ->leaf_table_slot t(table_address r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite <-V;apply(Keep(table_address r)88);[left;auto|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(NodeKeep:forall i off,w2n i<=cap ->off<=24 ->
memory t(node_field_word(array_nodes a)i(n2w off))=memory s(node_field_word(array_nodes a)i(n2w off))).
{ intros i off Li Lo.
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold contained_word;rewrite(bounded_node_field _ _ _ cap);[|pose proof(w2n_lt hp);lia|exact Li|rewrite Off;lia].
rewrite Off;lia. }
exists(array_nodes a),next;split;[exact(Slot 40 _ ltac:(lia) N40)|split;[exact(Slot 64 _ ltac:(lia) N64)|]].
intros i v Li L24 L8;apply(Alloc i v Li);unfold node_link in *;
[rewrite <-NodeKeep by lia;exact L24|rewrite <-NodeKeep by lia;exact L8].
Qed.

Lemma ready_member_kept {F}(s t:state 64 F)hp h q:
instance_ready s hp q ->w2n hp<=w2n h ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,instance_segments q b n ->contained_word b n a ->memory t a=memory s a) ->instance_ready t h q.
Proof.
intros(Base & W & Wide & Cont)Grow Dom Byte Keep;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp h _ _ _(table_lanes q)_ Cont Grow W eq_refl Dom Byte Keep).
Qed.

 
Lemma bouter_row {F}(s:state 64 F)h owns bs ts arr old others bw:
top_state s h owns bs ts arr old others ->gas_cell s bs 32=panSem.Word bw ->
exists rb,List.In rb old /\table_address rb=bw /\table_bytes rb=20 /\instance_ready s h rb.
Proof.
intros T Cell;destruct T as(_ & _ & _ & _ & _ & Bind & _ & ReadyOld & _).
destruct(row_binding_member s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre & rb & post & -> & ((_ & Slot) & Bytes & _)).
assert(In:List.In rb(pre++rb::post))by(apply List.in_or_app;right;left;reflexivity).
exists rb;split;[exact In|split;[|split;[exact Bytes|exact(ReadyOld rb In)]]].
cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
Qed.

Lemma union_arguments {F}(x:state 64 F) body ls rt:
code x=guest_table ->QJ.entry_call x(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]body ls rt ->
body=union_body /\exists dw sw,FLOOKUP(locals x)(strlit "binner")=Some(ValWord dw) /\eval x(RField 2(Var Local(strlit "s")))=Some(ValWord sw) /\
FLOOKUP ls(strlit "dst")=Some(ValWord dw) /\FLOOKUP ls(strlit "src")=Some(ValWord sw).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "binner")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 2(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,union_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _ [_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[dw ->]end.
match goal with H:snd (_,One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[sw ->]end.
split;[reflexivity|exists dw,sw;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.

Lemma outer_values_same_frame {F}(x y:state 64 F) tab P:
state_frame x=state_frame y ->outer_values x tab P ->outer_values y tab P.
Proof. intros E O;change(outer_values(state_frame y)tab P);rewrite <-E;exact O. Qed.

Lemma owned_mono {F}(s:state 64 F) tab bits(P Q:word 64->Prop):
(forall v,P v ->Q v) ->owned_terminal_table s tab bits P ->owned_terminal_table s tab bits Q.
Proof. intros PQ(nodes & next & N & X & A);exists nodes,next;split;[exact N|split;[exact X|intros i v L a b;exact(PQ v(A i v L a b))]]. Qed.

Lemma member_replace(o1 o2:list table_instance) q a q':
List.In q'(o1++q::o2) ->
(q'=q /\List.In(replace_arrays q a)(o1++replace_arrays q a::o2)) \/(q'<>q /\List.In q'(o1++o2) /\List.In q'(o1++replace_arrays q a::o2)).
Proof.
intros I;destruct(classic(q'=q))as[->|Ne];[left;split;[reflexivity|apply List.in_or_app;right;left;reflexivity]|right].
apply List.in_app_or in I;destruct I as[I|[E|I]].
- split;[exact Ne|split;apply List.in_or_app;left;exact I].
- exfalso;exact(Ne(eq_sym E)).
- split;[exact Ne|split;apply List.in_or_app;right;[exact I|right;exact I]].
Qed.

Lemma flookup_set_same {F}(x:state 64 F) k v:FLOOKUP(locals(set_var k v x))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. Qed.
Lemma flookup_set_other {F}(x:state 64 F) k j v:k<>j ->FLOOKUP(locals(set_var k v x))j=FLOOKUP(locals x)j.
Proof. intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. Qed.

Lemma owned_cell_kept {F}(s t:state 64 F)hp owns bs ts arr old others rows base len off:
top_state s hp owns bs ts arr old others ->owns base len ->off+8<=len ->
(forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x) ->
gas_cell t base off=gas_cell s base off.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) O Small Keep.
destruct(Bounds base len O)as(Lo & _ & Up).
unfold gas_cell;apply(Keep base len);[left;exact O|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(n2w 0:word 64));pose proof(w2n_lt hp);lia);pose proof(w2n_lt hp);lia.
Qed.

 
Import Qh1.
Definition miss_obligation {F}(initial:state 64 F) owns bs ts arr o b:=
forall u2 v2 r2 flag key src,reached QG.entry_call initial select_and_union u2 ->
FLOOKUP(locals u2)(strlit "bouter")=Some b ->
FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->
eval u2 select_inner=Some(ValWord(n2w 1)) ->
evaluate(select_and_union,u2)=(r2,v2) ->normal_control r2 ->
typed_arm_inv owns bs ts arr o b key src(state_frame u2) ->typed_frame_inv owns bs ts arr o b(state_frame v2) /\owns_kept owns(state_frame u2)(state_frame v2).

Theorem lookup_arm_words {F}(initial:state 64 F) owns bs ts arr o b:
mapped initial ->miss_obligation initial owns bs ts arr o b ->
forall u v r flag key src,reached QG.entry_call initial get_outer_entry u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(get_outer_entry,u)=(r,v) ->normal_control r ->
typed_arm_inv owns bs ts arr o b key src(state_frame u) ->typed_frame_inv owns bs ts arr o b(state_frame v) /\owns_kept owns(state_frame u)(state_frame v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
pose proof(path_code _ _ (proj1 M) _ _ R)as C.
pose proof R as R0;unfold get_outer_entry in R0,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock u=?0)eqn:Cl;[injection E as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call u(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]pc ls sh)by(exists vs;auto).
destruct(get_arguments u pc ls sh C Entry)as(-> & bw' & key' & Lbw & Ek & Lt & Lk).
rewrite fix_clock_evaluate in E.
set(eg:=set_locals ls(dec_clock u))in *.
destruct(evaluate(get_body,eg))as[res g0]eqn:Run.
destruct res as[[| | | |m| |]|];try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
pose proof(continuation_run(strlit "m")(Comb[One;One])_ _ get_inner_cont u _ _ _ m g0 Entry Run S1 S2)as Step1.
destruct(shaped_pair m S1)as(f & val & ->).
set(u1:=set_var(strlit "m")(panSem.RStruct[ValWord f;ValWord val])(set_locals(locals u)g0))in *.
destruct(evaluate(get_inner_cont,u1))as[r1 z]eqn:Cont;injection E as <- <-.
assert(Ru1:reached QG.entry_call initial get_inner_cont u1)by exact(reached_child _ _ _ _ _ _ R0 Step1).
assert(Fg:state_frame g0=state_frame eg)by exact(get_return_frame eg g0 _ C Run).
set(u2:=set_var(strlit "binner")(ValWord(n2w 0))u1).
assert(Ru2:reached QG.entry_call initial select_and_union u2)
by(eapply reached_child;[exact Ru1|exact(dec_run(strlit "binner")One(panLang.Const(n2w 0))select_and_union u1(ValWord(n2w 0))eq_refl eq_refl)]).
unfold get_inner_cont in Cont;rewrite evaluate_eqn in Cont;cbn[evaluate_body eval]in Cont.
rewrite(proj2(bool_decide_spec _)eq_refl)in Cont.
change(set_locals(locals u1|+(strlit "binner",ValWord(n2w 0)))u1)with u2 in Cont.
change(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm
(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))
(Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]))with select_and_union in Cont.
destruct(evaluate(select_and_union,u2))as[r2 z2]eqn:Body;injection Cont as <- <-.
change(typed_frame_inv owns bs ts arr o b(state_frame z2) /\owns_kept owns(state_frame u)(state_frame z2)).
assert(Lu2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals u2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold u2,u1;rewrite flookup_set_other by congruence;rewrite flookup_set_other by congruence;reflexivity. }
assert(Mloc:FLOOKUP(locals u2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold u2;rewrite flookup_set_other by discriminate;apply flookup_set_same. }
assert(G:eval u2 select_inner=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0))).
{ unfold select_inner;cbn[eval];rewrite Mloc;reflexivity. }
destruct(word_cmp Equal f(n2w 0))eqn:Fz.
{  
assert(Back:state_frame u=state_frame u2)by(change(state_frame u=state_frame g0);rewrite Fg;reflexivity).
rewrite Back;apply(Miss u2 z2 r2 flag key src Ru2);[rewrite Lu2 by discriminate;exact Lb|rewrite Lu2 by discriminate;exact Ls|exact G|exact Body|exact N|].
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & Rest);exists x0,h,old,others,Src,bw,ow;split;[|exact Rest].
rewrite Fx;change(state_frame u=state_frame g0);rewrite Fg;reflexivity. }
pose proof Body as Body0;unfold select_and_union in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If select_inner fresh_publication existing_inner,u2))as[ri zi]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br.
cbn[ValWord]in Br;rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Br;cbn[negb]in Br.
unfold existing_inner in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body eval]in Br;rewrite Mloc in Br.
replace(if 1 <? list.LENGTH[ValWord f;ValWord val]then Some(list.EL 1[ValWord f;ValWord val])else None)with(Some(ValWord val))in Br by reflexivity.
assert(Valid:is_valid_value u2 Local(strlit "binner")(ValWord val)=true).
{ unfold is_valid_value;change(match FLOOKUP(locals u2)(strlit "binner")with Some w=>bool_decide(shape_of(ValWord val)=shape_of w)|None=>false end=true).
unfold u2;rewrite flookup_set_same;apply(proj2(bool_decide_spec _));reflexivity. }
rewrite Valid in Br;injection Br as <- <-.
set(u3:=set_var(strlit "binner")(ValWord val)u2)in Body.
assert(Ru3:reached QG.entry_call initial inner_union_call u3)
by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ u2 u3 Br0)]).
assert(C3:code u3=guest_table)by exact(path_code _ _ (proj1 M) _ _ Ru3).
unfold inner_union_call in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval u3)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code u3)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(clock u3=?0)eqn:Cl2;[injection Body as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Entry2:QJ.entry_call u3(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(union_arguments u3 pc2 ls2 sh2 C3 Entry2)as(-> & dw & sw & Ldw & Esw & Ld & Lsr).
rewrite ?fix_clock_evaluate in Body.
set(en2:=set_locals ls2(dec_clock u3))in *.
destruct(evaluate(union_body,en2))as[res2 fin]eqn:Run2.
destruct res2 as[[| | | |rv| |]|];try solve[injection Body as <- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as <- <-;exact(False_ind _ N)|injection Body as <- <-].
change(typed_frame_inv owns bs ts arr o b(state_frame fin) /\owns_kept owns(state_frame u)(state_frame fin)).
assert(Ren:reached QG.entry_call initial union_body en2)
by(eapply reached_child;[exact Ru3|exact(called_run _ _ _ u3 _ _ _ Entry2)]).
assert(Fu3:state_frame u3=state_frame u)by(change(state_frame g0=state_frame u);rewrite Fg;reflexivity).
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx0:state_frame en2=state_frame x0)by(rewrite Fx;change(state_frame u3=state_frame u);exact Fu3).
assert(Ebw:bw'=bw)by(rewrite Lb,Eb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>resident_member x0 h others v /\~Src v /\v<>ow)in Own.
destruct(bouter_row x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
assert(Ov:outer_values x0 bw P).
{ pose proof(owned_outer_values x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Own). }
assert(Oven:outer_values eg bw P)by(apply(outer_values_same_frame x0 eg bw P);[rewrite Fx;reflexivity|exact Ov]).
assert(F1:f=n2w 1).
{ destruct(lookup_return_value eg g0 _ Run)as[E0|(st & vl & _ & _ & E1)].
- injection E0 as -> _;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as -> _;reflexivity. }
subst f.
destruct(outer_hit_owned eg g0 bw key' val P C Lt Lk Oven Run)as((q & Iq & Aq & Bq & Rq) & NSrc & Nw).
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
destruct(List.in_split q others Iq)as(o1 & o2 & Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[I|[<-|I]];[left;exact I|exfalso;apply NSrc;rewrite <-Aq,Aqs;exact Psrc|right;exact I]. }
assert(Edw:dw=val).
{ unfold u3 in Ldw;rewrite flookup_set_same in Ldw;injection Ldw as ->;reflexivity. }
assert(Es3:eval u3(RField 2(Var Local(strlit "s")))=Some(ValWord src)).
{ cbn[eval];unfold u3;rewrite flookup_set_other by discriminate;rewrite Lu2 by discriminate;rewrite Ls;reflexivity. }
assert(Esw':sw=src)by(rewrite Es3 in Esw;injection Esw as ->;reflexivity).
assert(HS:has_word en2(strlit "src")(table_address qs))by(unfold has_word;rewrite Aqs,<-Esw';exact Lsr).
assert(HD:has_word en2(strlit "dst")(table_address q))by(unfold has_word;rewrite Aq,<-Edw;exact Ld).
rewrite Eoth in T.
destruct(inner_union_step initial x0 en2 fin fin h owns bs ts arr old o1 q o2 qs rv M Ren Fx0 eq_refl HS HD Peer
ltac:(rewrite Bqs,Bq;reflexivity) Rq T Run2)as(h' & a & Grow & T2 & Ready2 & Keep).
assert(Dom:memaddrs fin=memaddrs x0).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run2));exact(f_equal(@memaddrs 64 F)Fx0). }
assert(Byte:be fin=be x0).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run2))));exact(f_equal(@be 64 F)Fx0). }
pose proof T as T';destruct T' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & OB & OT).
split.
2:{ intros base len addr O Cw;change(memory fin addr=memory u addr).
rewrite(Keep base len addr(or_introl O)Cw);exact(f_equal(fun x=>memory x addr)Fx). }
exists fin;split;[reflexivity|].
exists h',old,(o1++replace_arrays q a::o2),Src,bw,ow;split;[exact T2|split;[exact Eb|split]].
{ rewrite(owned_cell_kept x0 fin h owns bs ts arr old _ _ bs 80 32 T OB ltac:(lia) Keep);exact Cb. }
split;[exact Eo|split].
{ rewrite(owned_cell_kept x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia) Keep);exact Co. }
split.
{ intros w Sw;destruct(SrcP w Sw)as((q' & Iq' & A' & B') & Ne);split;[|exact Ne].
rewrite Eoth in Iq';destruct(member_replace o1 o2 q a q' Iq')as[(-> & I2)|(_ & _ & I2)].
- exists(replace_arrays q a);exact(conj I2(conj A' B')).
- exists q';exact(conj I2(conj A' B')). }
split.
{ apply(owned_mono fin bw _ P);[|rewrite <-Arb;apply(owned_terminal_segment_frame x0 fin h rb _ P Rrb);
[rewrite Arb;exact Own|exact Dom|intros b' n x Seg Cw;apply(Keep b' n x);[right;exists rb;split;[apply List.in_or_app;left;exact Irb|exact Seg]|exact Cw]]].
intros w((q' & Iq' & A' & B' & R') & NS & NO);split;[|split;[exact NS|exact NO]].
rewrite Eoth in Iq';destruct(member_replace o1 o2 q a q' Iq')as[(-> & I2)|(_ & I1 & I2)].
- exists(replace_arrays q a);exact(conj I2(conj A'(conj B' Ready2))).
- exists q';split;[exact I2|split;[exact A'|split;[exact B'|]]].
apply(ready_member_kept x0 fin h h' q' R'(proj1(conj Grow I))Dom Byte).
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists q';split;[apply List.in_or_app;right;exact I1|exact Seg]|exact Cw]. }
pose proof T as T'';destruct T'' as(_ & _ & _ & _ & _ & _ & _ & ReadyOld & _).
split;[|intros r' Ir Ar;apply(linked_segment_frame x0 fin h r'(ReadyOld r' Ir)(Lnk r' Ir Ar)Dom Byte);
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists r';split;[apply List.in_or_app;left;exact Ir|exact Seg]|exact Cw]].
destruct(tx_outer_member fin h' owns bs ts arr old _ ow T2
ltac:(rewrite(owned_cell_kept x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia) Keep);exact Co))as(qt & Iqt & Aqt & Rqt).
rewrite <-Aqt;apply(item_values_segment_frame x0 fin h' qt Src);[rewrite Aqt;exact Iv|exact Rqt|exact Dom|].
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists qt;split;[|exact Seg]|exact Cw].
apply List.in_or_app;right;apply List.in_app_or in Iqt;apply List.in_or_app.
destruct Iqt as[I|[E'|I]];[left;exact I|exfalso;apply Nw;rewrite <-Aq,<-Aqt,<-E';reflexivity|right;exact I].
Qed.


Theorem lookup_arm {F}(initial:state 64 F) owns bs ts arr o b:
mapped initial ->miss_obligation initial owns bs ts arr o b ->
forall u v r flag key src,reached QG.entry_call initial get_outer_entry u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(get_outer_entry,u)=(r,v) ->normal_control r ->
typed_arm_inv owns bs ts arr o b key src(state_frame u) ->typed_frame_inv owns bs ts arr o b(state_frame v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
exact(proj1(lookup_arm_words initial owns bs ts arr o b M Miss u v r flag key src R Lo Lb Ls Nf E N Arm)).
Qed.
End Q9o.

Module QaXD.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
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
Import QiN.
Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QqE Qbgy Qa61 QaXC Qaeu QatS.
Import QakT Qaj6 QUH QO1 Qqv Qq5 QeX Qbp Qanh Qajr QCE.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Q9o Qat6 Q7l Qbx Qah Qbnt.
Import Permutation.

Example new_keeps_records:
keeps_key(strlit "ts")ts_keepers(function_body guestFn_htab_new)=true /\
keeps_key(strlit "bs")after_init_name(function_body guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma top_heap_base {F}(s:state 64 F)hp owns bs ts arr old others:
top_state s hp owns bs ts arr old others ->sourceBase<=w2n hp.
Proof.
intros T;pose proof T as(_ & _ & _ & _ & _ & Bind & _ & ReadyOld & _).
destruct(row_binding_member s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre & rb & post & -> & _).
destruct(ReadyOld rb ltac:(apply List.in_or_app;right;left;reflexivity))as(Base & _ & Wide & Cont).
destruct(table_contents_segments s hp _ _ _ _ Cont Base Wide(table_address rb)88 ltac:(left;auto))as(_ & _ & Up);lia.
Qed.

 
Theorem alloc_step {F}(s t:state 64 F) hp owns bs ts arr old others:
mapped s ->top_state s hp owns bs ts arr old others ->evaluate(allocate_merge_inner,s)=(None,t) ->
exists top dst,w2n hp+88<=w2n top /\top_state t top owns bs ts arr old(dst::others) /\
FLOOKUP(locals t)(strlit "binner")=Some(ValWord(table_address dst)) /\table_address dst=hp /\table_bytes dst=32 /\
instance_ready t top dst /\(forall r,List.In r(old++others) ->table_address r<>hp) /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
(forall k,k<>strlit "binner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M T Run.
pose proof(top_heap_base s hp owns bs ts arr old others T)as Base.
pose proof T as(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT).
set(owns':=fun b n=>owns b n \/merge_gap bs arr b n).
assert(Grp':reusable_instance_group s hp owns'(old++others))by exact(proj2(reusable_group_with_gap s hp owns(merge_gap bs arr)_)(conj Grp Gap)).
assert(Bnd':forall b n,owns' b n ->w2n b+n<=w2n hp)
by(intros b n[O|(-> & ->)];[destruct(Bounds b n O);lia|unfold receipt_region_size;lia]).
destruct(merge_allocates_separated_inner s t hp owns'(old++others)M H Base Hi Ah Grp' Bnd' Run)
as(top & dst & Ht & At & Range & Hw & Adr & Bd & Sd & Rd & Ne & Grp2).
destruct(returning_local_call s t(Some(strlit "binner"))_ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(inner_lookup_parameters _ _ _ _ _ _ D Lookup)as(-> & _).
set(en:=set_locals ls(dec_clock s))in *.
assert(Men:mapped en)by exact M.
assert(Hen:heap_ptr_at en hp)by exact H.
assert(Below:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Bound;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(constructor_heap_prefix en mid hp rv Men Hen Hi Body a Bound). }
assert(Dom:memaddrs t=memaddrs s).
{ change(memaddrs(state_frame t)=memaddrs s);rewrite Frame;exact(proj1(evaluate_invariants _ _ _ _ Body)). }
assert(Byte:be t=be s).
{ change(be(state_frame t)=be s);rewrite Frame;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))). }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[->| ->].
- change(FLOOKUP(globals(state_frame t))(strlit "bs")=FLOOKUP(globals en)(strlit "bs"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals en)(strlit "bs")).
exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(function_body guestFn_htab_new,en)(proj1 M)(proj2 new_keeps_records)_ _ Body).
- change(FLOOKUP(globals(state_frame t))(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals en)(strlit "ts")).
exact(run_keeps_key _ _ (proj1 union_keeps_records)(function_body guestFn_htab_new,en)(proj1 M)(proj1 new_keeps_records)_ _ Body). }
assert(Cell:forall base len off,owns base len ->off+8<=len ->gas_cell t base off=gas_cell s base off).
{ intros base len off O Small;destruct(Bounds base len O)as(Lo & _ & Up);unfold gas_cell;apply Below.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists top,dst;split;[lia|split;[|split;[rewrite Adr;exact Hw|split;[exact Adr|split;[exact Bd|split;[exact Rd|split;[exact Ne|split;[exact Below|split;[|split;[exact Dom|exact Byte]]]]]]]]]].
2:{ intros k K;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(proj1(reusable_group_with_gap t top owns(merge_gap bs arr)_)Grp2)as(G1 & G2).
split;[exact Ht|split;[exact At|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(shape_rows s t bs _ old old);[|exact Bind|apply same_shape_refl].
intros spec I;split;[rewrite Dom;reflexivity|exact(Cell bs 80 _ OB(block_record_offsets spec I))]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[right;exact Iq|split;[split;[rewrite Dom;exact Dq|rewrite Cell with(len:=72);[exact Gq|exact OT|exact(tx_record_offsets spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;destruct(ReadyOld r I)as(B & W & Wide & Cont).
apply(ready_member_kept s t hp top r(conj B(conj W(conj Wide Cont)))ltac:(lia)Dom Byte).
intros b n a Seg Cw;apply Below;destruct(table_contents_segments s hp _ _ _ _ Cont B Wide b n Seg)as(_ & _ & Up).
unfold contained_word in Cw;lia. }
split.
{ apply(group_same t top owns(dst::old++others));[|exact G1].
intros x;cbn[List.In];rewrite !List.in_app_iff;cbn[List.In];tauto. }
split.
{ rewrite List.map_app;cbn[List.map].
apply(Permutation_NoDup(Permutation_middle _ _ _)).
constructor;[rewrite <-List.map_app;intros Inm;apply List.in_map_iff in Inm as(r & Ar & Ir);exact(Ne r Ir(eq_trans Ar Adr))|rewrite <-List.map_app;exact ND]. }
split;[intros q I;apply G2;rewrite List.in_app_iff in I;cbn[List.In]in I;cbn[List.In];rewrite List.in_app_iff;tauto|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Import Q0p QDo Q6R Qvq QahB Qb2 QcT Qlz Qbh Quq QeE Qj4 Qba Qal0 Qjz QbI.
Local Abbreviation set_body:=(function_body guestFn_htab_set).

Example set_keeps_records:
keeps_key(strlit "ts")ts_keepers set_body=true /\keeps_key(strlit "bs")after_init_name set_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma nodup_app_apart {A B}(f:A->B) l1 l2 a b:List.NoDup(map f(l1++l2)) ->List.In a l1 ->List.In b l2 ->f a<>f b.
Proof.
induction l1 as[|x l1 IH];intros ND Ia Ib E;[destruct Ia|].
cbn[List.app List.map]in ND;inversion ND as[|y ys Nx ND'];subst.
destruct Ia as[<-|Ia];[apply Nx;rewrite E;apply List.in_map;apply List.in_or_app;right;exact Ib|exact(IH ND' Ia Ib E)].
Qed.

Lemma owned_same {F}(x y:state 64 F) tab bits P:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->owned_terminal_table x tab bits P ->owned_terminal_table y tab bits P.
Proof.
intros D Mm(nodes & next & N & X & A);exists nodes,next;split;[exact(slot_same x y _ _ _ D Mm N)|split;[exact(slot_same x y _ _ _ D Mm X)|]].
intros i v L l24 l8;apply(A i v L);unfold node_link in *;rewrite <-Mm;assumption.
Qed.

 
Theorem publish_step {F}(w en fin:state 64 F) top owns bs ts arr pre rb post others qt key value ret(Q:word 64->Prop):
mapped en ->state_frame en=state_frame w ->
top_state w top owns bs ts arr(pre++rb::post)others ->
linked_or_empty w rb ->owned_terminal_table w(table_address rb)(n2w 20*n2w 8)%w Q ->Q value ->table_bytes rb=20 ->
List.In qt others ->table_bytes qt=20 ->indexed_row_key w(table_address qt)key ->
has_word en(strlit "t")(table_address rb) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(set_body,en)=(Some(panSem.Return ret),fin) ->
exists stop new,w2n top<=w2n stop /\top_state fin stop owns bs ts arr(pre++replace_arrays rb new::post)others /\
linked_or_empty fin(replace_arrays rb new) /\owned_terminal_table fin(table_address rb)(n2w 20*n2w 8)%w Q /\
(forall b n x,other_segments owns(pre++post++others)b n ->contained_word b n x ->memory fin x=memory w x) /\
memaddrs fin=memaddrs w /\be fin=be w.
Proof.
intros M Fen T Lnk Own Qv Brb Iqt Bqt Key Ht Hk Hv Run.
pose proof T as(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Tp & OB & OT).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++rb::post)++others) <->List.In x(rb::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Irb:List.In rb((pre++rb::post)++others))by(apply InEq;left;reflexivity).
assert(Iqt':List.In qt((pre++rb::post)++others))by(apply List.in_or_app;right;exact Iqt).
assert(Hen:heap_ptr_at en top)by(change(heap_ptr_at(state_frame en)top);rewrite Fen;exact H).
assert(ReadyRb:instance_ready en top rb).
{ change(instance_ready(state_frame en)top rb);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:reusable_instance_group en top owns(rb::rows)).
{ apply(reusable_rows_same_frame w en top owns _ Fen);exact(group_same w top owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(rb::rows) ->apart_from(merge_gap bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->table_address rb<>table_address q).
{ intros q I E.
rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;exact I. }
assert(GB:forall b n,merge_gap bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n top).
{ intros b n(-> & ->);unfold receipt_region_size;lia. }
assert(Rqt:reusable_instance_ready w top qt)by exact(proj1(proj1 Grp qt Iqt')).
destruct(indexed_row_key_owned w top qt key Rqt Key)as(Fit & Cells).
rewrite Bqt in Fit,Cells.
assert(Query:forall cell,query_words key(table_bytes rb)cell ->exists b n,other_segments owns rows b n /\contained_word b n cell).
{ intros cell Qc;rewrite Brb in Qc;destruct(Cells cell Qc)as(b & n & Seg & Cw);exists b,n;split;[right;exists qt;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
destruct(reusable_insert_keeps_gap en fin top owns(merge_gap bs arr)rb rows key value ret ReadyRb GrpE GapE Unique Bounds GB Query
ltac:(rewrite Brb;exact Fit)Hen Ah Hi M Ht Hk Hv Run)
as(stop & new & Hf & Af & Range & _ & Rd2 & Grp2 & Gap2 & Frame).
assert(MemE:forall x,memory en x=memory w x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory fin x=memory w x).
{ intros b n x O C;rewrite(Frame b n x O C);exact(MemE x). }
assert(DomR:memaddrs fin=memaddrs w).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(f_equal(@memaddrs 64 F)Fen). }
assert(ByteR:be fin=be w).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(f_equal(@be 64 F)Fen). }
 
assert(Trunc:truncate_row en top rb).
{ apply(truncate_row_data w en top rb(f_equal(@memory 64 F)Fen)(f_equal(@memaddrs 64 F)Fen)(f_equal(@be 64 F)Fen)).
split;[exact(proj1(proj1 Grp rb Irb))|exact Lnk]. }
assert(SizeStride:20<=table_stride rb).
{ destruct ReadyRb as(_ & _ & _ & _ & _ & _ & _ & _ & Shape);rewrite <-Brb.
destruct Shape as[(Lay & _ & _)|(pos & next & ((Lay & _) & _) & _)];destruct Lay as(_ & _ & _ & _ & S & _);exact S. }
assert(RQ:resident_table_query(table_address rb)top(array_keys(table_arrays_at rb))(array_nodes(table_arrays_at rb))
(array_order(table_arrays_at rb))(array_capacity(table_arrays_at rb))(Qar.table_stride rb)key 20).
{ apply resident_from_separation;[lia|exact SizeStride|exact Fit| |].
- intros a Qa;destruct(Cells a Qa)as(b & n & Seg & Cw).
destruct Rqt as(B & _ & Wide & Rc).
destruct(reusable_table_contents_segments w top _ _ _ _ Rc B Wide b n Seg)as(_ & _ & Up);unfold contained_word in Cw;lia.
- intros a Qa Reg;destruct(Cells a Qa)as(b & n & Seg & (Lo & Up)).
assert(Ne:table_address rb<>table_address qt)by(apply Unique;unfold rows;rewrite !List.in_app_iff;tauto).
pose proof(proj2 Grp rb qt Irb Iqt' Ne)as Ap.
unfold table_regions,outside_array in Reg.
destruct Reg as[R|[R|[R|R]]];apply R;
[destruct(Ap b n(table_address rb)88 Seg ltac:(left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;right;left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;right;right;auto))as[X|X]];lia. }
assert(OwnE:owned_terminal_table en(table_address rb)(n2w(table_bytes rb)*n2w 8)%w Q)
by(rewrite Brb;exact(owned_same w en _ _ Q(f_equal(@memaddrs 64 F)Fen)MemE Own)).
destruct(valued_set_resident_key en fin top rb key value ret Q Trunc Hen Ah Hi ltac:(rewrite Brb;exact RQ) M Ht Hk Hv Qv OwnE Run)as(TR & Own2).
assert(LinkedT:linked_or_empty fin(replace_arrays rb new)).
{ destruct TR as[(Rr & L)|(nodes & order & stop' & _ & _ & (Rr & L))];
[rewrite(ready_same_reusable fin stop top(replace_arrays rb new)rb Rd2 Rr eq_refl);exact L|
rewrite(ready_same_reusable fin stop stop'(replace_arrays rb new)_ Rd2 Rr eq_refl);exact L]. }
 
assert(Slot:forall base len off',owns base len ->off'+8<=len ->gas_cell fin base off'=gas_cell w base off').
{ intros base len off' O Small;destruct(Bounds base len O)as(Lo & _ & Up);unfold gas_cell;apply(Keep base len);[left;exact O|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia. }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals fin)k=FLOOKUP(globals w)k).
{ intros k[-> | ->].
- rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(set_body,en)(proj1 M)(proj2 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "bs"))Fen).
- rewrite(run_keeps_key _ _ (proj1 union_keeps_records)(set_body,en)(proj1 M)(proj1 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "ts"))Fen). }
set(old':=pre++replace_arrays rb new::post).
assert(InEq2:forall x,List.In x(replace_arrays rb new::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
exists stop,new;split;[exact(proj1 Range)|split;[|split;[exact LinkedT|split;[rewrite <-Brb;exact Own2|split;[exact Keep|split;[exact DomR|exact ByteR]]]]]].
split;[exact Hf|split;[exact Af|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(shape_rows w fin bs _ (pre++rb::post)old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|exact(Slot bs 80 _ OB(block_record_offsets spec I))].
- unfold old';apply List.Forall2_app;[apply same_shape_refl|constructor;[repeat split|apply same_shape_refl]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[exact Iq|split;[split;[rewrite DomR;exact Dq|rewrite Slot with(len:=72);[exact Gq|exact OT|exact(tx_record_offsets spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]];[| exact Rd2|].
all:apply(ready_member_kept w fin top stop r);[apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto|exact(proj1 Range)|exact DomR|exact ByteR|].
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(group_same fin stop owns _ _ InEq2);exact Grp2|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Import QacP.
Example htab_set_decl:FLOOKUP guest_table(strlit "htab_set")=
Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(set_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma set_arguments {F}(x:state 64 F) body ls rt:
code x=guest_table ->
QJ.entry_call x(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]body ls rt ->
body=set_body /\exists tw kw vw,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord tw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord kw) /\
FLOOKUP(locals x)(strlit "binner")=Some(ValWord vw) /\
FLOOKUP ls(strlit "t")=Some(ValWord tw) /\FLOOKUP ls(strlit "key")=Some(ValWord kw) /\FLOOKUP ls(strlit "value")=Some(ValWord vw).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[|discriminate Args].
destruct(eval x(Var Local(strlit "binner")))as[c|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,htab_set_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _ [_;_;_] [_;_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _ [_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[tw ->]end.
match goal with H:snd (_,One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[kw ->]end.
match goal with H:snd (_,One)=shape_of c |- _=>destruct(shaped_one c(eq_sym H))as[vw ->]end.
split;[reflexivity|exists tw,kw,vw;split;[exact A|split;[exact K|split;[exact V|split;[reflexivity|split;reflexivity]]]]].
Qed.

Lemma top_state_same_frame {F}(x y:state 64 F) h owns bs ts arr old others:
state_frame x=state_frame y ->top_state x h owns bs ts arr old others ->top_state y h owns bs ts arr old others.
Proof.
intros E(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & Rest).
destruct(frame_memory x y E)as(Dm & Mm).
split;[change(heap_ptr_at(state_frame y)h);rewrite <-E;exact H|split;[exact Ah|split;[exact Hi|split;[|split;[|split;[|split;[|split;[|split]]]]]]]].
- change(FLOOKUP(globals(state_frame y))(strlit "bs")=Some(ValWord bs));rewrite <-E;exact Bs.
- change(FLOOKUP(globals(state_frame y))(strlit "ts")=Some(ValWord ts));rewrite <-E;exact Ts.
- apply(List.Forall2_impl(R1:=represents_block_row x bs));[|exact Bind].
intros spec r(Sl & Rb);exact(conj(slot_same x y _ _ _ Dm Mm Sl)Rb).
- intros spec I;destruct(TxB spec I)as(q & Iq & Sl & Rb);exists q;exact(conj Iq(conj(slot_same x y _ _ _ Dm Mm Sl)Rb)).
- intros r I;exact(ready_frame x y h r(eq_sym E)(ReadyOld r I)).
- exact(reusable_rows_same_frame x y h owns _ (eq_sym E) Grp).
- exact(conj ND(conj Gap(conj Bounds Rest))).
Qed.

Lemma call_normal_none {F}(s t:state 64 F) d f args r:
evaluate(Call(Some(d,None))f args,s)=(r,t) ->normal_control r ->r=None.
Proof.
intros E N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|];[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|];[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock s=?0);[injection E as <- <-;exact(False_ind _ N)|].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[[| | | |v| |]|]u];
try solve[injection E as <- <-;first[exact(False_ind _ N)|reflexivity]];
destruct d as[[[] k]|];
repeat match type of E with context[if ?c then _ else _]=>destruct c end;
injection E as <- <-;first[exact(False_ind _ N)|reflexivity].
Qed.

Lemma nodup_middle_apart {A B}(f:A->B) pre x post rest r:
List.NoDup(map f((pre++x::post)++rest)) ->List.In r(pre++post) ->f r<>f x.
Proof.
intros ND I E;rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND;rewrite <-E,<-List.map_app;apply List.in_map.
apply List.in_app_or in I;apply List.in_or_app;destruct I as[I|I];[left;exact I|right;apply List.in_or_app;left;exact I].
Qed.

Example miss_names:fresh_publication=Seq allocate_merge_inner publish_merge_inner.
Proof. reflexivity. Qed.

Import Qh1.
Theorem miss_arm {F}(initial:state 64 F) owns bs ts arr o b:
mapped initial ->miss_obligation initial owns bs ts arr o b.
Proof.
intros M u2 v2 r2 flag key src Ru2 Lb Ls G Body N Arm.
pose proof(path_code _ _ (proj1 M) _ _ Ru2)as C2.
assert(Hb:bool_decide(@n2w 64 1=n2w 0)=false)
by(destruct(bool_decide(@n2w 64 1=n2w 0))eqn:X;[apply bool_decide_spec in X;exfalso;exact(QaXC.one_nonzero X)|reflexivity]).
unfold select_and_union in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If select_inner fresh_publication existing_inner,u2))as[ri w2]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br;cbn[ValWord]in Br;rewrite Hb in Br;cbn[negb]in Br.
rewrite miss_names in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(allocate_merge_inner,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|].
{ exfalso;injection Br as E1 E2;subst ri w2;injection Body as E3 E4;subst r2 v2.
pose proof(call_normal_none u2 w1 _ _ _ _ Ba N)as X;discriminate X. }
destruct ri as[ri|].
{ exfalso;injection Body as E3 E4;subst r2 v2.
pose proof(call_normal_none w1 w2 _ _ _ _ Br N)as X;discriminate X. }
assert(Rif:reached QG.entry_call initial(If select_inner fresh_publication existing_inner)u2)
by(eapply reached_child;[exact Ru2|apply seq_left_run]).
assert(Rfresh:reached QG.entry_call initial fresh_publication u2).
{ pose proof(reached_child _ _ _ _ _ _ Rif(branch_run _ fresh_publication existing_inner u2(n2w 1)G))as Rb.
exact Rb. }
rewrite miss_names in Rfresh.
assert(Ralloc:reached QG.entry_call initial allocate_merge_inner u2)by(eapply reached_child;[exact Rfresh|apply seq_left_run]).
assert(Rpub:reached QG.entry_call initial publish_merge_inner w1)by(eapply reached_child;[exact Rfresh|exact(seq_right_run _ _ _ _ Ba)]).
assert(Runion:reached QG.entry_call initial inner_union_call w2)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ _ _ Br0)]).
pose proof(path_mapped _ _ _ _ M Ru2)as M2.
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx2:state_frame x0=state_frame u2)by(rewrite Fx;reflexivity).
destruct(frame_memory x0 u2 Fx2)as(Dm2 & Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(top_state_same_frame x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)
as(top1 & dst & G1 & T1 & Lbin & Adst & Bdst & Rdst & Ne1 & Below1 & Loc1 & Dom1 & Byte1).
pose proof T as(H0 & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
 
assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->instance_segments q c n ->contained_word c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq & _ & Wq & Cq).
destruct(reusable_table_contents_segments x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_ & _ & Up);unfold contained_word in Cw;lia. }
destruct(bouter_row x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & Bqt & _)).
assert(Aqt:table_address qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:reusable_instance_ready x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->instance_segments q c n ->contained_word c n a ->memory w1 a=memory x0 a)
by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
 
pose proof(mapped_preserved _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=guest_table)by exact(proj1 Mw1).
unfold publish_merge_inner in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)
by(exists vs;auto).
destruct(set_arguments w1 pc ls sh Cw1 Es)as(-> & tw & kw & vw & Ltw & Ekw & Lvw & Lt & Lk & Lv).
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
set(P:=fun v=>resident_member x0 h others v /\~Src v /\v<>ow)in Own.
set(Q:=fun v=>resident_member w1 top1(dst::others)v /\~Src v /\v<>ow).
assert(Own1:owned_terminal_table w1(table_address rb)(n2w 20*n2w 8)%w Q).
{ apply(owned_mono w1 _ _ P Q);[|apply(owned_terminal_segment_frame x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(ready_member_kept x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q & Iq & Aq & _) & _);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:indexed_row_key w1(table_address qt)key)by(apply(indexed_row_key_frame x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:linked_or_empty w1 rb)by exact(linked_segment_frame x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(publish_step w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb
(or_intror Iqt)Bqt Key1 ltac:(unfold has_word;rewrite Arb;exact Lt)Lk Lv Rs)
as(stop & new & Gs & T2 & Lnk2 & Own2 & Keep2 & Dom2 & Byte2).
 
set(w2:=set_locals(locals w1)fs)in *.
assert(Cw2:code w2=guest_table)by exact(path_code _ _ (proj1 M) _ _ Runion).
unfold inner_union_call in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval w2)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code w2)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(clock w2=?0)eqn:Cl2;[injection Body as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Eu:QJ.entry_call w2(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(union_arguments w2 pc2 ls2 sh2 Cw2 Eu)as(-> & dw & sw & Ldw & Esw & Ld & Lsr).
rewrite ?fix_clock_evaluate in Body.
set(eu:=set_locals ls2(dec_clock w2))in *.
destruct(evaluate(union_body,eu))as[res2 fu]eqn:Ru.
destruct res2 as[[| | | |rv2| |]|];try solve[injection Body as <- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as <- <-;exact(False_ind _ N)|injection Body as <- <-].
change(typed_frame_inv owns bs ts arr o b(state_frame fu) /\owns_kept owns(state_frame u2)(state_frame fu)).
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
assert(Esw':sw=src)by(change(eval w1(RField 2(Var Local(strlit "s")))=Some(ValWord sw))in Esw;cbn[eval]in Esw;rewrite Ls1 in Esw;injection Esw as ->;reflexivity).
subst dw sw.
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
assert(Ren:reached QG.entry_call initial union_body eu)by(eapply reached_child;[exact Runion|exact(called_run _ _ _ w2 _ _ _ Eu)]).
set(old':=pre++replace_arrays rb new::post).
assert(InRows2:forall q,List.In q others ->List.In q(pre++post++dst::others))
by(intros q I;rewrite !List.in_app_iff;cbn[List.In];tauto).
assert(ReadyD:instance_ready fs stop dst).
{ apply(ready_member_kept w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(inner_union_step initial fs eu fu fu stop owns bs ts arr old' [] dst others qs rv2 M Ren eq_refl eq_refl
ltac:(unfold has_word;rewrite Aqs;exact Lsr)ltac:(unfold has_word;rewrite Adst;exact Ld)
ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Ru)
as(h3 & a3 & G3 & T3 & Ready3 & Keep3).
assert(Dom3:memaddrs fu=memaddrs fs)by exact(proj1(evaluate_invariants _ _ _ _ Ru)).
assert(Byte3:be fu=be fs)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ru)))).
assert(InRows3:forall q,List.In q(old'++others) ->List.In q(old'++[]++others))by(intros q I;exact I).
assert(KeepAll:forall q c n a,List.In q others ->instance_segments q c n ->contained_word c n a ->memory fu a=memory x0 a).
{ intros q c n a I Seg Cw.
rewrite(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror I))Seg)))Cw).
rewrite(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q I)Seg)))Cw).
exact(KeepX1 q c n a(List.in_or_app _ _ _(or_intror I))Seg Cw). }
assert(Irb'2:List.In(replace_arrays rb new)(old'++[]++others))by(apply List.in_or_app;left;unfold old';apply List.in_or_app;right;left;reflexivity).
pose proof T2 as(_ & _ & _ & _ & _ & _ & _ & ReadyOld2 & _).
assert(Rrb2:instance_ready fs stop(replace_arrays rb new))by(apply ReadyOld2;unfold old';apply List.in_or_app;right;left;reflexivity).
assert(KeepRb:forall c n a,instance_segments(replace_arrays rb new)c n ->contained_word c n a ->memory fu a=memory fs a)
by(intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ _(conj Irb'2 Seg)))Cw)).
pose proof(Bounds bs 80 OB)as(BL & _ & BU).
pose proof(Bounds ts 72 OT)as(TL & _ & TU).
split.
2:{ intros base len addr O Cw;change(memory fu addr=memory u2 addr).
rewrite(Keep3 base len addr(or_introl O)Cw),(Keep2 base len addr(or_introl O)Cw).
apply Below1;destruct(Bounds base len O)as(_ & _ & HiB);unfold contained_word in Cw;lia. }
exists fu;split;[reflexivity|].
exists h3,old',(replace_arrays dst a3::others),Src,bw,ow;split;[exact T3|split;[exact Eb|split]].
{ rewrite(owned_cell_kept fs fu stop owns bs ts arr old' _ _ bs 80 32 T2 OB ltac:(lia)Keep3).
rewrite(owned_cell_kept w1 fs top1 owns bs ts arr _ _ _ bs 80 32 T1 OB ltac:(lia)Keep2).
unfold gas_cell;rewrite K1;[exact Cb|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia]. }
split;[exact Eo|split].
{ rewrite(owned_cell_kept fs fu stop owns bs ts arr old' _ _ ts 72 32 T2 OT ltac:(lia)Keep3).
rewrite(owned_cell_kept w1 fs top1 owns bs ts arr _ _ _ ts 72 32 T1 OT ltac:(lia)Keep2).
unfold gas_cell;rewrite K1;[exact Co|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia]. }
split.
{ intros v Sv;destruct(SrcP v Sv)as((q & Iq & Aq & Bq) & Ne);split;[exists q;split;[right;exact Iq|split;[exact Aq|exact Bq]]|exact Ne]. }
split.
{ apply(owned_mono fu _ _ Q).
- intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
destruct Iq as[<-|Iq].
+ exists(replace_arrays dst a3);split;[left;reflexivity|split;[exact Aq|split;[exact Bq|exact Ready3]]].
+ exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(ready_member_kept fs fu stop h3 q);[|exact G3|exact Dom3|exact Byte3|].
* apply(ready_member_kept w1 fs top1 stop q Rq Gs Dom2 Byte2).
intros c n a Seg Cw;exact(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q Iq)Seg)))Cw).
* intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror Iq))Seg)))Cw).
- rewrite <-Arb;change(owned_terminal_table fu(table_address(replace_arrays rb new))(n2w 20*n2w 8)%w Q).
exact(owned_terminal_segment_frame fs fu stop(replace_arrays rb new)_ Q Rrb2 Own2 Dom3 KeepRb). }
split.
{ destruct(T3)as(_ & _ & _ & _ & _ & _ & _ & _ & Grp3 & _).
rewrite <-Aqt;apply(item_values_segment_frame x0 fu h3 qt Src).
- rewrite Aqt;exact Iv.
- exact(proj1(proj1 Grp3 qt ltac:(apply List.in_or_app;right;right;exact Iqt))).
- rewrite Dom3,Dom2,D1;reflexivity.
- intros c n a Seg Cw;exact(KeepAll qt c n a Iqt Seg Cw). }
intros r Ir Ar;unfold old' in Ir;apply List.in_app_or in Ir;destruct Ir as[Ir|[<-|Ir]].
- exfalso;destruct T3 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & ND3 & _).
apply(nodup_middle_apart table_address pre(replace_arrays rb new)post _ r ND3);[apply List.in_or_app;left;exact Ir|rewrite Ar;exact(eq_sym Arb)].
- exact(linked_segment_frame fs fu stop(replace_arrays rb new)Rrb2 Lnk2 Dom3 Byte3 KeepRb).
- exfalso;destruct T3 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & ND3 & _).
apply(nodup_middle_apart table_address pre(replace_arrays rb new)post _ r ND3);[apply List.in_or_app;right;exact Ir|rewrite Ar;exact(eq_sym Arb)].
Qed.
End QaXD.

Module Qbc0.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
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
Import QiN.
Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QqE Qbgy Qa61 QaXC Qaeu QatS.
Import QakT Qaj6 QUH QO1 Qqv Qq5 QeX Qbp Qanh Qajr QCE.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Q9o QaXD Qj4 Qlz QbH.

Lemma load_word {F}(s:state 64 F) e v:eval s(panLang.Load One e)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(eval s e)as[[[a]| | ]|];try discriminate.
cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[|discriminate].
destruct(memory s a)as[w];intros E;injection E as <-;exists w;reflexivity.
Qed.

 
Definition storage_seed {F}(y:state 64 F) owns bs ts arr:=
forall h old others bw ow,top_state y h owns bs ts arr old others ->
gas_cell y bs 32=panSem.Word bw ->gas_cell y ts 32=panSem.Word ow ->
exists Src:word 64->Prop,(forall v,Src v ->inner_member others v /\v<>ow) /\
owned_terminal_table y bw(n2w 20*n2w 8)%w(fun v=>resident_member y h others v /\~Src v /\v<>ow) /\
item_values y ow Src /\(forall r,List.In r old ->table_address r=bw ->linked_or_empty y r).
End Qbc0.

Module QaoJ.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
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
Import QiN.
Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QqE Qbgy Qa61 QaXC Qaeu QatS.
Import QakT Qaj6 QUH QO1 Qqv Qq5 QeX Qbp Qanh Qajr QCE.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Q9o QaXD Qj4 Qlz QbH.

Import Qbc0.

Theorem top_union_step_frame {F}(initial s t:state 64 F) hp owns bs ts arr old others off bspec tspec:
mapped initial ->reached QG.entry_call initial(direct_union off)s ->
List.In bspec(block_rows++[account_index_table]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->
top_state s hp owns bs ts arr old others ->evaluate(direct_union off,s)=(None,t) ->
exists h pre dst post a,old=pre++dst::post /\leaf_table_slot s bs off(table_address dst) /\w2n hp<=w2n h /\
top_state t h owns bs ts arr(pre++replace_arrays dst a::post)others /\
(forall b n x,other_segments owns(pre++post++others)b n ->contained_word b n x ->memory t x=memory s x) /\
memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M At Ib Ob It Ot Wd(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT) Run.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(row_binding_member s bs _ old bspec Bind Ib)as(pre & dst & post & -> & Rd).
destruct(TxB tspec It)as(src & Isrc & Rs).
pose proof Rd as((Dd & Sd) & Bd & Std);pose proof Rs as((Ds & Ss) & Bsr & Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
destruct(direct_union_return s t off bs ts(table_address src)(table_address dst)C Bs Ts(conj Dd Sd)(conj Ds Ss)Run)
as(en & fin & ret & Edge & Dst & Src & Fen & Eu & Ft).
assert(Root:reached QG.entry_call initial union_body en)by(eapply reached_child;[exact At|exact Edge]).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Fen;exact H).
assert(ReadyDst:instance_ready en hp dst).
{ change(instance_ready(state_frame en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:reusable_instance_group en hp owns(dst::rows)).
{ apply(reusable_rows_same_frame s en hp owns _ Fen);exact(group_same s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->apart_from(merge_gap bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:table_bytes src=table_bytes dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->table_address dst<>table_address q).
{ intros q I E.
rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in *;exact I. }
assert(GB:forall b n,merge_gap bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold receipt_region_size;lia. }
destruct(union_keeps_gap initial en fin hp owns(merge_gap bs arr)dst rows src ret M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h & a & Hf & Af & Range & _ & ReadyNew & Grp2 & Gap2 & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & ByteR & _).
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo & _ & Up).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(state_frame t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(union_body,en)(eq_trans(path_code _ _ (proj1 M) _ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(state_frame t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(run_keeps_key _ _ (proj1 union_keeps_records)(union_body,en)(path_code _ _ (proj1 M) _ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(old':=pre++replace_arrays dst a::post).
assert(InEq2:forall x,List.In x(replace_arrays dst a::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:heap_ptr_at t h)by(change(heap_ptr_at(state_frame t)h);rewrite Ft;exact Hf).
exists h,pre,dst,post,a;split;[reflexivity|split;[exact(conj Dd Sd)|split;[lia|]]].
split;[|split;[exact Keep|split;[exact DomR|exact ByteR]]].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(shape_rows s t bs _ (pre++dst::post) old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|].
unfold gas_cell;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(block_record_offsets spec I)].
- unfold old';apply List.Forall2_app;[apply same_shape_refl|constructor;[repeat split|apply same_shape_refl]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[exact Iq|split;[split|split;[exact Bq|exact Sq]]].
- rewrite DomR;exact Dq.
- unfold gas_cell in *;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(tx_record_offsets spec I)]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]].
2:{ change(instance_ready(state_frame t)h(replace_arrays dst a));rewrite Ft;exact ReadyNew. }
all:assert(Rr:instance_ready s hp r)by(apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto).
all:destruct Rr as(Base & W & Wide & Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
all:apply(table_contents_frame s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(group_same t h owns _ _ InEq2);exact(reusable_rows_same_frame fin t h owns _ Ft Grp2)|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Lemma slot_unique {F}(s:state 64 F) b off v v':leaf_table_slot s b off v ->leaf_table_slot s b off v' ->v=v'.
Proof. intros(_ & A)(_ & B);rewrite A in B;injection B as ->;reflexivity. Qed.

Lemma bound_member {F}(s:state 64 F) base specs items sp:
List.Forall2(represents_block_row s base)specs items ->List.In sp specs ->exists r,List.In r items /\represents_block_row s base sp r.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros I;[destruct I|].
destruct I as[<-|I];[exists r;split;[left;reflexivity|exact R]|destruct(IH I)as(q & Iq & Rq);exists q;split;[right;exact Iq|exact Rq]].
Qed.

Lemma bound_rows_distinct {F}(s:state 64 F) base specs items:
List.Forall2(represents_block_row s base)specs items ->List.NoDup(map table_address items) ->
forall sp1 sp2 a1 a2,List.In sp1 specs ->List.In sp2 specs ->record_offset sp1<>record_offset sp2 ->
leaf_table_slot s base(record_offset sp1)a1 ->leaf_table_slot s base(record_offset sp2)a2 ->a1<>a2.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros ND sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E;[destruct I1|].
cbn[List.map]in ND;apply List.NoDup_cons_iff in ND as[Nin ND'].
destruct I1 as[<-|I1];destruct I2 as[<-|I2].
- exact(Ne eq_refl).
- destruct(bound_member s base xs rs sp2 Rest I2)as(q & Iq & (Sq & _)).
pose proof(slot_unique s base _ _ _ S1(proj1 R))as X1;pose proof(slot_unique s base _ _ _ S2 Sq)as X2.
apply Nin;replace(table_address r)with(table_address q)by congruence;apply List.in_map;exact Iq.
- destruct(bound_member s base xs rs sp1 Rest I1)as(q & Iq & (Sq & _)).
pose proof(slot_unique s base _ _ _ S2(proj1 R))as X1;pose proof(slot_unique s base _ _ _ S1 Sq)as X2.
apply Nin;replace(table_address r)with(table_address q)by congruence;apply List.in_map;exact Iq.
- exact(IH ND' sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E).
Qed.

 
Definition seed_facts {F}(s:state 64 F) h(old others:list table_instance)(Src:word 64->Prop) bs ts bw ow:=
gas_cell s bs 32=panSem.Word bw /\gas_cell s ts 32=panSem.Word ow /\
(forall v,Src v ->inner_member others v /\v<>ow) /\
owned_terminal_table s bw(n2w 20*n2w 8)%w(fun v=>resident_member s h others v /\~Src v /\v<>ow) /\
item_values s ow Src /\(forall r,List.In r old ->table_address r=bw ->linked_or_empty s r).

 
Theorem seed_union_step {F}(initial s t:state 64 F) hp owns bs ts arr old others off bspec tspec Src bw ow:
mapped initial ->reached QG.entry_call initial(direct_union off)s ->
List.In bspec(block_rows++[account_index_table]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->
top_state s hp owns bs ts arr old others ->seed_facts s hp old others Src bs ts bw ow ->
evaluate(direct_union off,s)=(None,t) ->
exists h old',w2n hp<=w2n h /\top_state t h owns bs ts arr old' others /\seed_facts t h old' others Src bs ts bw ow.
Proof.
intros M At Ib Ob It Ot Wd Off T(Cb & Co & SrcP & Own & Iv & Lnk) Run.
destruct(top_union_step_frame initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)
as(h & pre & dst & post & a & Eold & Sdst & G & T2 & Keep & Dom & Byte).
pose proof T as(H & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
assert(NDold:List.NoDup(map table_address old))by(rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND)).
destruct(bound_member s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(r32 & _ & (S32 & _)).
assert(A32:table_address r32=bw)by(cbn[record_offset]in S32;pose proof(proj2 S32)as E;rewrite Cb in E;injection E as ->;reflexivity).
rewrite A32 in S32.
assert(Dne:table_address dst<>bw).
{ apply(bound_rows_distinct s bs _ old Bind NDold bspec(Build_record_table 32 20 24 32)_ _ Ib ltac:(cbn;tauto));
[rewrite Ob;cbn[record_offset];exact Off|rewrite Ob;exact Sdst|exact S32]. }
destruct(bouter_row s hp owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
set(rows:=pre++post++others).
assert(Irbr:List.In rb rows).
{ rewrite Eold in Irb;apply List.in_app_or in Irb;unfold rows;rewrite !List.in_app_iff.
destruct Irb as[I|[E|I]];[tauto|exfalso;apply Dne;rewrite E;exact Arb|tauto]. }
assert(KeepOf:forall q,List.In q rows ->forall c n x,instance_segments q c n ->contained_word c n x ->memory t x=memory s x)
by(intros q I c n x Seg Cw;exact(Keep c n x(or_intror(ex_intro _ q(conj I Seg)))Cw)).
assert(Oth:forall q,List.In q others ->List.In q rows)by(intros q I;unfold rows;rewrite !List.in_app_iff;tauto).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & _ & _)).
assert(Aqt:table_address qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++replace_arrays dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(owned_cell_kept s t hp owns bs ts arr old others rows bs 80 32 T OB ltac:(lia)Keep);exact Cb|].
split;[rewrite(owned_cell_kept s t hp owns bs ts arr old others rows ts 72 32 T OT ltac:(lia)Keep);exact Co|].
split;[exact SrcP|split].
{ apply(owned_mono t _ _(fun v=>resident_member s hp others v /\~Src v /\v<>ow)).
- intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[exact Iq|split;[exact Aq|split;[exact Bq|]]].
exact(ready_member_kept s t hp h q Rq G Dom Byte(KeepOf q(Oth q Iq))).
- rewrite <-Arb;apply(owned_terminal_segment_frame s t hp rb _ _ Rrb);[rewrite Arb;exact Own|exact Dom|exact(KeepOf rb Irbr)]. }
split.
{ destruct T2 as(_ & _ & _ & _ & _ & _ & _ & _ & Grp2 & _).
rewrite <-Aqt;apply(item_values_segment_frame s t h qt Src);[rewrite Aqt;exact Iv| |exact Dom|exact(KeepOf qt(Oth qt Iqt))].
exact(proj1(proj1 Grp2 qt(List.in_or_app _ _ _(or_intror Iqt)))). }
intros r Ir Ar;apply List.in_app_or in Ir;destruct Ir as[Ir|[E|Ir]].
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;left;exact Ir).
exact(linked_segment_frame s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
- exfalso;apply Dne;rewrite <-Ar,<-E;reflexivity.
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;right;right;exact Ir).
exact(linked_segment_frame s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
Qed.

 






Import Qac8 QoW Qdt QdA.

 
Lemma indexed_item_values {F}(s:state 64 F)hp r sources:
reusable_instance_ready s hp r ->indexed_inner_values s r sources ->
item_values s(table_address r)(registered_storage_table sources).
Proof.
intros(Base & W & Wide & Rep)Values.
destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & Count & Ord).
exists pos,(array_order(table_arrays_at r)),(array_nodes(table_arrays_at r));split;[exact Count|split;[exact Ord|split;[exact Ns|]]].
intros j I.
destruct(memory s(order_slot(array_order(table_arrays_at r))j))as[i]eqn:Oi.
destruct(memory s(node_field_word(array_nodes(table_arrays_at r))i(n2w 8)))as[v]eqn:Vi.
exists i,v;split;[reflexivity|split;[exact Vi|]].
exact(Values j pos i v Count I Oi Vi).
Qed.

 
End QaoJ.

Module QbiF.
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
Import Qdu QaPS QaGY Qa3 QY QT QU Qj3 QaH0 QyD QnR QQ Qa2 Qac QbL QkB QarL Qbh QaH QaQ QN Qam Qar QaoJ QaJ Qad Qbe QaS Qd4 Qb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Theorem tx_mark_mutable {F}(s t:state 64 F) bs tx msg fence first(owns:word 64->N->Prop) hp0 row name key:
runtime_tables_owning s bs tx msg fence first owns ->List.In row tx_rows ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
List.In (record_offset row) [8;24;40;56] -> heap_ptr_at s hp0 ->mutable_cells s t tx hp0.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bound).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & ListEq & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready & Apart).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros Read Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(heap_fold s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(journal_mutable_spec off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(row_binding_member s tx tx_rows fresh spec Tx InSpec)as(preR & q & postR & PartsR & (Sq & _)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(reusable_address_unique s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(nodup_app_inv _ _ ND))as Dist.
assert(Ne:table_address item<>table_address q).
{ rewrite map_app in Dist.
refine(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))row spec _ _ Member InSpec _ Slot Sq).
intro E;apply Mut;now rewrite <-E. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(reusable_set_segment en fin hp item key (n2w 1) ret Re Ptr Limit Me T Key V Body b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
Qed.

Theorem block_mark_mutable {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop) hp0 ret:
runtime_tables_owning s bs tx msg fence first owns ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at s hp0 ->mutable_cells s t tx hp0.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready & Apart).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(heap_fold s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(journal_mutable_spec off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(row_binding_member s tx tx_rows fresh spec Tx InSpec)as(preR & q & postR & PartsR & (Sq & _)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(reusable_address_unique s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(nodup_app_inv _ _ ND))as Dist.
assert(Ne:table_address item<>table_address q).
{ apply(nodup_app_distinct old fresh item q Dist);[rewrite Parts;apply in_elt|exact Iq]. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(reusable_set_segment en fin hp item key (n2w 1) rv Re Ptr Lim Me T K V Body b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
Qed.


Lemma mutable_member {F}(s:state 64 F)tx hp h off r old fresh warm owns:
List.Forall2(represents_block_row s tx)tx_rows fresh ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
List.In off [16;32;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s h r ->
List.In r((old++fresh)++warm).
Proof.
intros Tx G I Slot Tr.
destruct(journal_mutable_spec off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(row_binding_member s tx tx_rows fresh spec Tx InSpec)as(pre & q & post & Parts & (Sq & _)).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
assert(q=r)by(apply(reusable_address_unique s hp h q r (proj1(proj1 G q Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
now subst q.
Qed.

 
Lemma mutable_append {F}(s u t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
mutable_cells s u tx hp ->memaddrs u=memaddrs s ->be u=be s ->
(forall off,List.In off [16;32;48;64] ->gas_cell u tx off=gas_cell s tx off) ->
runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at u stop ->mutable_cells u t tx stop ->mutable_cells s t tx hp.
Proof.
intros Past D B Slots(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _) Ptr Step off r I Slot Tr b len a Seg Cell.
pose proof(heap_fold u stop h Ptr H)as Eq;subst h.
pose proof(Past off r I Slot Tr)as Keep.
pose proof(truncate_row_segments s u hp r Tr D B Keep)as Mid.
assert(Su:gas_cell u tx off=Word(table_address r))by(now rewrite Slots).
pose proof(mutable_member u tx stop hp off r old fresh warm _ Tx G I Su Mid)as Im.
rewrite(Step off r I Su (conj(proj1(proj1 G r Im))(proj2 Mid)) b len a Seg Cell).
exact(Keep b len a Seg Cell).
Qed.

Lemma mutable_heap_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
mutable_cells s t tx hp.
Proof.
intros(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _) Ptr Keep off r I Slot Tr b len a Seg Cell.
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
pose proof(mutable_member s tx hp hp off r old fresh warm _ Tx G I Slot Tr)as Im.
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len G Im Seg)as Low.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold contained_word in Cell;apply Keep;lia.
Qed.
End QbiF.

Module QbsM.
Import QaGx.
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
Import QbiE QbiF Qp5 QaPS Qby Qas QY QnR QHw QpJ QZ QaE QiL QQ QqE QkC QN Qam Qfe Qad Qgo Qae.
Import Qaw Qdh Qv6 Qar QaH QEM Qbh QaJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition storage_live_row {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64) L (r:table_instance):=
(exists hp old fresh warm,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
inner_extended s bs pl rows n bo arr tx log builder msg fence first L /\List.In r(L++(old++fresh)++warm)).
Definition storage_live_cell {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64) L (a:word 64):=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a \/
exists r b len,storage_live_row s bs pl rows n bo arr tx log builder msg fence first L r /\instance_segments r b len /\contained_word b len a.
Section StorageFrame.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64)(L:list table_instance).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,storage_live_cell s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a.
Lemma storage_row_keep r b len a:storage_live_row s bs pl rows n bo arr tx log builder msg fence first L r ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem storage_live_tables:
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq & old & fresh & warm & Lay) Ext.
pose proof Lay as(Hq & _).
pose proof(heap_fold s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Layt:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r & b & len & I & Sg & C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(storage_row_keep r b len a);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:reusable_instance_group t stop(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(storage_row_keep r b len x);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(heap_fold t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End StorageFrame.

Definition storage_witness_keys:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;
builder_index_name false;journal_key;strlit "journal";strlit "journal_cap"].

 
Theorem storage_witness_frame {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L hp top:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->G s ->R s ->w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) ->
(forall a,storage_live_cell s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a) ->
((forall a,driver_input_word head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros builder G R M (Pair & (Warm & Fields) & Early) Rows After O BA Low Ptr Pt Al Span Names D B Slab Initial Keep.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h Ptr(proj1 Lay))as E;subst h.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _ & _ & _ & Tx & _ & Group & _).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;now left).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;now left).
split.
- intros LowKeep;split.
+ refine(beacon_key_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
M Pair Lay Pt Al Span BG TG _ _ D B Low ltac:(lia) ltac:(lia) Slab _).
* apply Names;cbn;tauto.
* intros [];apply Names;cbn;tauto.
* intros a [C|[C|[C|(r & b & len & I & S & C)]]];apply Keep;[now left|right;now left|right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror I)))).
+ pose proof(w2n_lt hp);split.
* split.
-- apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply Keep;right;right;now left|exact Warm].
-- apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
* intros a E;rewrite <-(Early a E).
destruct E as[Old|New];[exact(Initial a Old)|exact(LowKeep a (or_intror New)(proj1 New))].
- destruct(storage_live_tables s t bs pl rows n bo arr tx log builder msg fence first hp top L Ptr Pt Al
Span D B Keep BG TG RM Ext)as((ht & old' & fresh' & warm' & New) & Et).
pose proof(heap_fold t top ht Pt(proj1 New))as E;subst ht.
refine(query_rows_preserved s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp top old fresh warm old' fresh' warm' L
Rows Lay New (proj1 Span) After D B _ _ _ Et _ _).
+ intros k I;apply Names;cbn in I|-*;tauto.
+ intros a C;apply Keep;right;now left.
+ intros a C;apply Keep;right;right;right;now left.
+ intros off r I Slot Tr b len a Seg C.
pose proof(mutable_member s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
+ intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End QbsM.

Module QbpY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QAj QcM QCA QCt QCQ Qab QBg Qrt.
Import QxU Qac.
Import Qaw Qbn QbU Qbd.
Import QaQ QbL.

Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QaA QwR.
Import QFx.
Import Qto QAc QsM.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import QGR Q9W Q8m Qr7 QHw QEM Qar Qam Qdh Qbh QkB Qb2 Qd4 Qhw QnR QaH QiL QaE QQ Qke.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu Qa72 QeR Qbl Qel QJh Qbt Qa4 QQ QbK QiL QaE Qbk Qae QXP Qaf ProtectedGlobal QnR.
Import Q5V Qbiz Qsj QdM QKJ QB3.
Import Qr7 QHw Q8m Qaa QeT.
Local Opaque guest_table guestAst evaluate.
Definition gallow(l:list string.string):=fun g=>existsb(fun h=>bool_decide(g=h))(List.map strlit l).




Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
 
Definition within {F}(p:prog 64)(e:state 64 F)(Q:funname ->state 64 F ->prog 64 ->state 64 F ->Prop):=
forall s0 site0 g a0 p0 ls0 rt0,reached p e site0 s0 ->calls_here site0 g a0 ->QJ.entry_call s0 g a0 p0 ls0 rt0 ->Q g s0 p0(set_locals ls0(dec_clock s0)).


Section GetAccount.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
 


 


 


Theorem reader_invocation root(start:state 64 F) site f args:mapped start ->arithmetic_reader 8 f=true ->preserves_invocation root start P site f args.
Proof.
intros Ms Hf s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(reader_entry s t f args p ls rt r(proj1 M)Hf En Run)as(Mz & Gz & Dz & Bz & _).
apply(live_transfer bs pl rows n bo arr tx floor log kbuf address builder msg fence first Before After s t);[|exact Dz|exact Bz|exact Live].
unfold memory_globals;rewrite Mz,Gz;reflexivity.
Qed.


 


Ltac gpick Ag:=unfold gallow in Ag;simpl in Ag;
repeat(apply orb_true_iff in Ag as[Ag|Ag];[apply bool_decide_spec in Ag;subst|]);try(apply bool_decide_spec in Ag;subst);try discriminate Ag.


 










 


End GetAccount.
End QbpY.

Module QbsN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QAj QcM QCA QCt QCQ Qab QBg Qrt.
Import QxU Qac.
Import Qaw Qbn QbU Qbd.
Import QaQ QbL.

Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QaA QwR.
Import QFx.
Import Qto QAc QsM.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import QGR Q9W Q8m Qr7 QHw QEM Qar Qam Qdh Qbh QkB Qb2 Qd4 Qhw QnR QaH QiL QaE QQ Qke.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu Qa72 QeR Qbl Qel QJh Qbt Qa4 QQ QbK QiL QaE Qbk Qae QXP Qaf ProtectedGlobal QnR.
Import Qsj QdM QKJ QB3.
Import Qr7 QHw Q8m Qaa QeT.
Import QbpY Q5V Qbiz.
Local Opaque guest_table guestAst evaluate.
Section SetCode.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
 


 
Definition copy_entry(e:state 64 F):=exists dst size,has_word e(strlit "dst")dst /\has_word e(strlit "n")(n2w size) /\
size+32<dimword 64 /\w2n dst+size<=dimword 64 /\
forall a,wit_footprint e bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n dst \/w2n dst+size<=w2n a.
 


 


End SetCode.
End QbsN.

Module QbW0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QAj QcM QCA QCt QCQ Qab QBg Qrt.
Import QxU Qac.
Import Qaw Qbn QbU Qbd.
Import QaQ QbL.

Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QaA QwR.
Import QFx.
Import Qto QAc QsM.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import QGR Q9W Q8m Qr7 QHw QEM Qar Qam Qdh Qbh QkB Qb2 Qd4 Qhw QnR QaH QiL QaE QQ Qke.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu Qa72 Qbl Qel QJh Qbt Qa4 QQ QbK QiL QaE Qbk QXP Qaf ProtectedGlobal QnR.
Import Qsj QdM QKJ QB3.
Import Qr7 QHw Q8m Qaa.
Import Qbiz.
Import QbpY QbsN Q5V QoV Qna QeR Qjj QbPI QaON Qnk Qae Qod QyL QbC Qau QeT.
Local Opaque guest_table guestAst evaluate.


Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
Section Destroy.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
 


End Destroy.
End QbW0.

Module Qb3q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB QiL Qxp QkA QuM Qa7 QaB QAj QcM QCA QCt QCQ Qhw Qab QBg Qrt QoW.
Import Qac.
Import Qdh Qar Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM QaH.
Import Qhr QyX QA8 QxA Qfx QfE Qbb Qah QuV QFC QqW QQ QaA QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.

Import QaS Qa2 QaD Qd4 Qh6 QoG.
Import QyD Qv6 Qn4 QDh Qia QaG.
Import QDu QxY QAt QlT QlN.
Import Qi4 Qlz.
Import QHj.
Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QGc QCl.
Import QHB QAZ QtD QAw QwI Qwe.
Import QHF QGv QHU.
Import QHZ QAp QHb Qjz.
Import QFE.
Import QGR QHc QHV QBQ QsY QGX QxU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu QB3 Qa72 QeR Qbl Qel QJh Qbt Qa4 QQ QbK QiL QaE Qbk Qae QXP Qaf ProtectedGlobal QnR.
Import Qbwg QbpY QbsN Q5V QbW0 QKJ QdM QeT.
Import Q9W Q8m QHw Qr7 Qbiz QaAG.
Local Opaque guest_table guestAst evaluate.


Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
Section DestroyStorage.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
 






 


 


 


End DestroyStorage.
End Qb3q.

Module Qb3r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB QiL Qxp QkA QuM Qa7 QaB QAj QcM QCA QCt QCQ Qhw Qab QBg Qrt QoW.
Import Qac.
Import Qdh Qar Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM QaH.
Import Qhr QyX QA8 QxA Qfx QfE Qbb Qah QuV QFC QqW QQ QaA QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.

Import QaS Qa2 QaD Qd4 Qh6 QoG.
Import QyD Qv6 Qn4 QDh Qia QaG.
Import QDu QxY QAt QlT QlN.
Import Qi4 Qlz.
Import QHj.
Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QGc QCl.
Import QHB QAZ QtD QAw QwI Qwe.
Import QHF QGv QHU.
Import QHZ QAp QHb Qjz.
Import QFE.
Import QGR QHc QHV QBQ QsY QGX QxU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu QB3 Qa72 QeR Qbl Qel QJh Qbt Qa4 QQ QbK QiL QaE Qbk Qae QXP Qaf ProtectedGlobal QnR.
Import QbeG Qb3q Qbwg QbpY QbsN Q5V QbW0 QKJ QdM QeT.
Import Q9W Q8m QHw Qr7 Qbiz QaAG.
Local Opaque guest_table guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
Section DestroyStorage3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
 
Definition jdel_facts3(e:state 64 F):=exists addr,has_word e(strlit "t")address /\has_word e(strlit "key")addr /\
(forall hp outer rws,transaction_storage_directory e tx hp log kbuf outer rws ->
w2n tx+72<=w2n(table_address outer) /\ordered_journal_updates(function_body guestFn_jdel)e log).








End DestroyStorage3.
End Qb3r.

Module QbRk.
Import Base.
Import words alignment.
Import panSem.
Import Qdh Qaw Qbd Qaz Qjz QRw QaX Qad Qar.
Open Scope N_scope.

Theorem rollback_sk_buffer_resident_query {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r((old++fresh)++warm) ->table_bytes r<=64 ->
let a:=table_arrays_at r in
resident_table_query(table_address r)hp(array_keys a)(array_nodes a)(array_order a)
(array_capacity a)(table_stride r)(block_key_address bs)(table_bytes r).
Proof.
intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _ & Bounds) Member Width.
assert(Buf:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity. }
apply(allocated_region_supplies_resident_query hp r (block_key_address bs) 8).
- apply aligned_align.
- exact Width.
- exact(proj2(proj2(Bounds _ _ Buf))).
- intros b len c k (-> & ->) Seg;exact(proj2(proj1 Group r Member) _ _ c k Buf Seg).
Qed.
End QbRk.

Module QbRl.
Import Base.
Import words.
Import panSem.
Import QHw QyD Qv6 QaH Qdh Qaw Qam Qar Qad Qbd Qaz Qrt QtD Qb2 QY QaD QcF.
Open Scope N_scope.

Theorem rollback_footprint_sk_buffer {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log<=w2n tx ->
wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->
w2n a+8<=w2n buf \/w2n buf+64<=w2n a.
Proof.
intros buf(hp & old & fresh & warm & Layout) BsBuf Log Tx Fp.
change(runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H & _ & _ & _ & TxEnd & Fence & _ & _ & _ & _ & _ & _ & _ & Group & _).
assert(Buf:message_table_regions bs pl rows n bo arr tx log builder fence first buf 64).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity. }
destruct Fp as[B|[T|[M|[J|(r & b & len & Row & Seg & Cell)]]]];unfold contained_word in *;try lia.
assert(Away:segment_apart buf 64 b len);[|unfold segment_apart in Away;lia].
destruct Row as[(h & os & fs & ws & L & Lay & Ext & I)|[(h & off & Ptr & O & Field & Trunc)|(h & outer & peers & Dir & InRow)]].
- destruct(Ext h os fs ws Lay)as(G & _);exact(proj2(proj1 G r I)buf 64 b len Buf Seg).
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
exact(proj2(proj1 Group r I)buf 64 b len Buf Seg).
- destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (Outer & Bound & Rows & _) & _).
assert(Head:w2n log<=w2n(table_address r) /\truncate_row s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R & _ & B & _);split;[lia|exact R]]. }
destruct Head as(B & ((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)).
destruct Lay as((K & Nend & Oend) & Key & KeyEnd & _).
left;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Import string.
Import mlstring.
Import QbsN QU QT.




Import finite_map.
Import panProps.
Import Ast.
Import QN QaE Qr7 QcS Qae QQ.
End QbRl.

Module QclV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB QiL Qxp QkA QuM Qa7 QaB QAj QcM QCA QCt QCQ Qhw Qab QBg Qrt QoW.
Import Qac.
Import Qdh Qar Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM QaH.
Import Qhr QyX QA8 QxA Qfx QfE Qbb Qah QuV QFC QqW QQ QaA QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.

Import QaS Qa2 QaD Qd4 Qh6 QoG.
Import QyD Qv6 Qn4 QDh Qia QaG.
Import QDu QxY QAt QlT QlN.
Import Qi4 Qlz.
Import QHj.
Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QGc QCl.
Import QHB QAZ QtD QAw QwI Qwe.
Import QHF QGv QHU.
Import QHZ QAp QHb Qjz.
Import QFE.
Import QGR QHc QHV QBQ QsY QGX QxU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu QB3 Qa72 QeR Qbl Qel QJh Qbt Qa4 QQ QbK QiL QaE Qbk Qae QXP Qaf ProtectedGlobal QnR.
Import Qb3r QbRk QbRl QbeG Qb3q Qbwg QbpY QbsN Q5V QbW0 QKJ QdM QeT.
Import Q9W Q8m QHw Qr7 Qbiz QaAG.
Local Opaque guest_table guestAst evaluate.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
 


 


Section DestroyStorage4.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(block_key_address bs).
Hypothesis SkHi:w2n(block_key_address bs)+64<=w2n log.
 




 






End DestroyStorage4.
End QclV.

Module Qcyu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB QiL Qxp QkA QuM Qa7 QaB QAj QcM QCA QCt QCQ Qhw Qab QBg Qrt QoW.
Import Qac.
Import Qdh Qar Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM QaH.
Import Qhr QyX QA8 QxA Qfx QfE Qbb Qah QuV QFC QqW QQ QaA QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.

Import QaS Qa2 QaD Qd4 Qh6 QoG.
Import QyD Qv6 Qn4 QDh Qia QaG.
Import QDu QxY QAt QlT QlN.
Import Qi4 Qlz.
Import QHj.
Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QGc QCl.
Import QHB QAZ QtD QAw QwI Qwe.
Import QHF QGv QHU.
Import QHZ QAp QHb Qjz.
Import QFE.
Import QGR QHc QHV QBQ QsY QGX QxU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu QB3 Qa72 QeR Qbl Qel QJh Qbt Qa4 QQ QbK QiL QaE Qbk Qae QXP Qaf ProtectedGlobal QnR.
Import Qb3r QbRk QbeG Qb3q Qbwg QbpY QbsN Q5V QbW0 QKJ QdM QeT.
Import Q9W Q8m QHw Qr7 Qbiz QaAG.
Import QclV QbQ8 QbRl.
Local Opaque guest_table guestAst evaluate.


Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
Lemma marks_frame {F}(x y:state 64 F) tx:memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->marks_row x tx ->marks_row y tx.
Proof.
intros Mm Gg Dd Bb Mr h H;unfold heap_ptr_at in H;rewrite Gg in H;destruct(Mr h H)as(r & S & Tr);exists r;split.
- unfold gas_cell in *;rewrite Mm;exact S.
- exact(truncate_row_data x y h r Mm Dd Bb Tr).
Qed.
 


 


 


Section MarksPaths.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\marks_row x tx.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(block_key_address bs).
Hypothesis SkHi:w2n(block_key_address bs)+64<=w2n log.


 




End MarksPaths.
End Qcyu.

Module QaY2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB QiL Qxp QkA QuM Qa7 QaB QAj QcM QCA QCt QCQ Qhw Qab QBg Qrt QoW.
Import Qac.
Import Qdh Qar Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM QaH.
Import Qhr QyX QA8 QxA Qfx QfE Qbb Qah QuV QFC QqW QQ QaA QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.

Import QaS Qa2 QaD Qd4 Qh6 QoG.
Import QyD Qv6 Qn4 QDh Qia QaG.
Import QDu QxY QAt QlT QlN.
Import Qi4 Qlz.
Import QHj.
Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QGc QCl.
Import QHB QAZ QtD QAw QwI Qwe.
Import QHF QGv QHU.
Import QHZ QAp QHb Qjz.
Import QFE.
Import QGR QHc QHV QBQ QsY QGX QxU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu QB3 Qa72 QeR Qbl Qel Qbt Qa4 QQ QbK QiL QaE Qbk Qae QXP Qaf ProtectedGlobal QnR.
Import Qb3r QbRk QbeG Qb3q Qbwg QbpY QbsN Q5V QbW0 QKJ QdM QeT.
Import Q9W Q8m QHw Qr7 Qbiz QaAG.
Import QclV.
Import Qcyu QbQ8 QbRl QJh Q9l QaA Qgf Qah QjZ.
Local Opaque guest_table guestAst evaluate.


Definition gs_head_set:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")
[panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 24)]);Var Local(strlit "k");Const(n2w 1)].


Definition gs_allow:=gallow["node_new_branch";"scratch_alloc";"node_new_leaf";"compact_to_nibbles";"node_new_hashed";"node_new_ext";"_resolve_step";"_decode_step";
"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_header";"_decode_witness_node_body";"rlp_item_total_unchecked";"rlp_list_to_slices";"scratch_release";
"_decode_witness_node_mpt";"scratch_mark";"rlp_item_total";"htab_grow";"rlp_list_count";"rlp_read_length";"keccak_f1600";"_decode_witness_node";"mpt_fail";
"nodedb_lookup";"decode_account_from_leaf";"ws_account_leaf";"ws_get_account_optional";"decode_witness_to_mpt";"trap_with";"keccak_absorb_block";"memzero";
"trie_walk";"key_to_nibbles";"rlp_fail";"rlp_item";"bswap64";"htab_new_node";"memcpy";"htab_new_internal";"htab_first_diff";"htab_new_leaf";"htab_find_leaf";
"htab_get";"u256_from_be";"rlp_decode_fully";"heap_release";"trie_lookup";"keccak256";"alloc";"heap_mark";"ws_storage_trie";"memeq";"ws_storage_root_of";
"ws_get_storage";"record_pre_state_read";"stor_lookup";"htab_set";"sk_make";"get_storage"].
Local Transparent ep_bodyof.


Local Opaque ep_bodyof.


 


Section GetStorage2.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\marks_row x tx.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(block_key_address bs).
Hypothesis SkHi:w2n(block_key_address bs)+64<=w2n log.




 


End GetStorage2.
End QaY2.

Module QclW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB QiL Qxp QkA QuM Qa7 QaB QAj QcM QCA QCt QCQ Qhw Qab QBg Qrt QoW.
Import Qac.
Import Qdh Qar Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM QaH.
Import Qhr QyX QA8 QxA Qfx QfE Qbb Qah QuV QFC QqW QQ QaA QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.

Import QaS Qa2 QaD Qd4 Qh6 QoG.
Import QyD Qv6 Qn4 QDh Qia QaG.
Import QDu QxY QAt QlT QlN.
Import Qi4 Qlz.
Import QHj.
Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QGc QCl.
Import QHB QAZ QtD QAw QwI Qwe.
Import QHF QGv QHU.
Import QHZ QAp QHb Qjz.
Import QFE.
Import QGR QHc QHV QBQ QsY QGX QxU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu QB3 Qa72 QeR Qbl Qel Qbt Qa4 QQ QbK QiL QaE Qbk Qae QXP Qaf ProtectedGlobal QnR.
Import Qb3r QbRk QbeG Qb3q Qbwg QbpY QbsN Q5V QbW0 QKJ QdM QeT.
Import Q9W Q8m QHw Qr7 Qbiz QaAG.
Import QclV.
Import QaY2 Qtk Qcyu QbQ8 QbRl QJh Q9l QaA Qgf Qah QjZ.
Local Opaque guest_table guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.




 


Section SkMake3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\linked_rows x bs tx msg.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(block_key_address bs).
Hypothesis SkHi:w2n(block_key_address bs)+64<=w2n log.


End SkMake3.
Section GetStorage3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\linked_rows x bs tx msg.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(block_key_address bs).
Hypothesis SkHi:w2n(block_key_address bs)+64<=w2n log.




 


End GetStorage3.
End QclW.

Module QbHK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QAj QcM QCA QCt QCQ Qab QBg Qrt.
Import QxU Qac.
Import Qaw Qbn QbU Qbd.
Import QaQ QbL.

Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QaA QwR.
Import QFx.
Import Qto QAc QsM.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHV QBQ QoG Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import Qv6 QDh Qn4.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import Q9W Q8m QEM Qam Qdh Qbh Qb2 Qhw QnR QaH QiL QaE QQ.
Import QbWJ.
Import QbeG QIL QGR QHw Qr7 Qar QauP Qd4 QkB.
Import QbQ8.
Import Qtk QclW QaGW Qdo QcT Qke QHc.
Local Opaque guest_table guestAst evaluate.
 


Lemma live_row_bounds {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len:
heap_ptr_at s hp ->live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r ->instance_segments r b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros H Lr Sg.
assert(Rd:reusable_instance_ready s hp r).
{ destruct Lr as[(hp' & o' & f' & w' & L' & Lay' & Ie & I)|[(hp' & off & H' & Io & Gc & Tr)|(hp' & outer & rws & Dir & Ir)]].
- pose proof Lay' as(H'' & _);pose proof(heap_fold s hp hp' H H'')as Eq;subst hp'.
destruct(Ie hp o' f' w' Lay')as(Gr' & _);exact(proj1(proj1 Gr' r I)).
- pose proof(heap_fold s hp hp' H H')as Eq;subst hp';exact(proj1 Tr).
- pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(heap_fold s hp hp' H H0)as Eq;subst hp'.
destruct Sd as(TrO & _ & Rows & _).
destruct Ir as[->|I];[exact(proj1 TrO)|exact(proj1(proj1(Rows r I)))]. }
destruct Rd as(Bq & Wq & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide b len Sg).
Qed.
 


 
End QbHK.

Module QaLc.
Import Qbd Q12 Qaw Qam.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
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
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qco.
Import Qbh QaH Qdc.
Import Q2o Qd4 Qb2 Qh6 Qax7.
Import QaK9 QaIC QaJ1 QSt QaGq Qanf QaLa Qamu QagC QdL Qdj Qg9 QQ QkB Qdz Qck QcK Qch Qje QG Qac Qbp QaG QjF QfH QbS QpL.
Local Abbreviation body:=after_storage_mark.
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qafd QhX Qhc.
Local Example suffix_keeps_nibble : keeps_key nibble_key after_mpt_calls body=true.
Proof. vm_compute; reflexivity. Qed.
Theorem storage_suffix_input_word input ctxt s0 k sys s t rv nib cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
heap_ptr_at s cap ->w2n cap<=w2n heap_limit ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n sponge_frontier<=w2n a ->w2n nib+64<=w2n a ->
(exists b n,regions b n /\contained_word b n a /\88<=w2n b /\24<=n /\w2n b+n<=w2n cap) ->
storage_cache_sites s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low (b & n & Region & Cell & BL & Size & Top) Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C;pose proof Cell as [Lo End].
refine(checked_returning_heap_frame body s (word_points_to a(memory s a)) index_query_leaf 14 body C _ ltac:(vm_compute;reflexivity) s t rv (reached_root _ _) Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite <-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(reached_exit_clock _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold index_query_leaf in Q;apply existsb_exists in Q;destruct Q as(fn & In & Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(storage_cache_setter_source s en C Here)as(cache & tab & key & value & Origin & Read & T & K & V).
destruct(Sites cache en tab Origin Read Here T)as(hp & row & Ptr & <- & Ready & Sep).
destruct(observed_output_floor table_set_entry_observer body s en setter (w2n cap) setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi))) Here eq_refl)as(h & Bound & Grow & Limit).
rewrite Ptr in Bound;injection Bound as <-.
exact(reusable_set_segment en z hp row key value val Ready Ptr Limit (path_mapped _ _ _ _ M All) T K V Done b n a BL Size ltac:(lia) (proj1(apart_as_segments _ _)Sep b n Region) Cell).
- lookup_merge_table_body Look (function_body guestFn_decode_account_from_leaf).
exact(storage_account_decoder_word start s en z cap a lower val M Base Root U P (installed_root_constants _ _ _ k D) H Hi ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(storage_trie_word en z nib a val (path_code _ _ C _ _ Here) K Low Done).
- lookup_merge_table_body Look (function_body guestFn_keccak256).
exact(storage_witness_hash_word start s en z cap a val M Base Root H Hi ltac:(lia) ltac:(lia) Here Done).
- lookup_merge_table_body Look (function_body guestFn_decode_witness_to_mpt).
exact(storage_witness_decoder_word start s en z cap a lower val M Base Root U P H Hi ltac:(lia) ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_rlp_validate_items).
exact(storage_validator_word start en z a lower val M Base All U P ltac:(lia) ltac:(lia) Done).
Qed.
End QaLc.

Module QaFw.
Import QaGx.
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
Import Q5i Qp5 QbsM Qas QcC QT Qah Qav QHw Qar QbHK QaH0 Qap QpJ QZ Qak QaE Qe6 QQ Qcc Qab Qai QSt Qan QJ Qcf Qaa QN Qam QG Qanf QaLc Qafd Qfe Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))storage_reader_names.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member after_storage_mark)
storage_witness_keys=true.
Proof. vm_compute; reflexivity. Qed.
Definition storage_read_regions {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L b len:=
((b=bs /\len=80) \/(b=tx /\len=72) \/(b=msg /\len=176) \/(b=log /\len=journal_bytes) \/
exists r,storage_live_row s bs pl rows n bo arr tx log builder msg fence first L r /\instance_segments r b len) \/
(b=log /\len=w2n fence-w2n log) \/ (b=pl /\len=64) \/ (b=bo /\len=72).

Theorem storage_witness_split input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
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
((forall a,driver_input_word head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time.
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al').
unfold heap_ptr_at in P;rewrite P in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Names:forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=journal_bytes)by reflexivity || (vm_compute;discriminate).
assert(W:forall b len a,X b len ->contained_word b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
refine(storage_witness_frame head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp top
Ms Gs Rs After O BA DirLow H P Al' Span Names D Byte _ _ _).
- intros a A E;apply(W log(w2n fence-w2n log)a);[right;left;auto|unfold contained_word;lia|lia|lia|lia|lia].
- assert(Bo:w2n bo+72<=w2n hp).
{ pose proof(early_below_heap s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1(proj1 Gs)) H (bo+n2w 64)%w ltac:(unfold system_early_catalog_cells;cbn[List.In];tauto))as B.
rewrite frame_slot_offset in B by(pose proof(w2n_lt arr);lia);lia. }
pose proof(w2n_lt hp);intros a [<-|[<-|[<-|[<-|[]]]]].
all: first [apply(W pl 64 _);[right;right;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia|lia|lia|lia|rewrite frame_slot_offset by lia;lia]
|apply(W bo 72 _);[right;right;right;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia|lia|lia|lia|rewrite frame_slot_offset by lia;lia]].
- intros a I.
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
Qed.

Definition storage_input_prefix (pl b:word 64) (len:N):=
b=n2w 88 /\len=w2n pl-88.

Theorem storage_witness_joint input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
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
FLOOKUP(globals head)nibble_key=Some(ValWord nib) ->
storage_cache_sites s (storage_input_prefix pl) ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
G t /\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound HeadNib Prefix Cache Run Time.
destruct(storage_witness_split input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time)as(Next & Rows).
split;[apply Next|exact Rows].
intros a A Low.
destruct A as[Old|(_ & _ & Sfront & _ & Gap)].
- pose proof(w2n_lt arr);destruct Old as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Low by lia;lia.
- pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower (storage_input_prefix pl)
Decl Sys At U Pair H Limit Nib Sfront (Gap nib HeadNib));[|exact Prefix|exact Run|exact Time].
exists (n2w 88:word 64),(w2n pl-88);split;[split;reflexivity|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n a)in Sfront;lia.
Qed.
End QaFw.

Module QaKC.
Import Base Classical.
Import words.
Import QaFw Qar Qam.
Open Scope N_scope.

 
Lemma cache_input_gap (pl bs msg:word 64) item :
88<=w2n pl ->w2n pl<=w2n msg+176 ->
(forall c k,instance_segments item c k ->
(w2n pl+64<=w2n c /\ w2n c+k<=w2n bs) \/ w2n msg+176<=w2n c) ->
apart_from (storage_input_prefix pl) item.
Proof.
intros Low High Loc b n c k [-> ->] In.
destruct(Loc c k In)as[[L _]|L];left;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QaKC.

Module QajL.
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
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import Qg2 QaH QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.
Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL QkB Qke QJd Qto Qd4 Qa2.
Import Qgn Qa3.
Import QD4.
Import Qaqe.
Theorem block_read_mark_high {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Ready:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(reusable_set_high en fin hp item key (n2w 1) rv Ready Ptr Lim Me T K V Body)as High.
intros a Big;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(High a Big).
Qed.
End QajL.

Module Qp3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QD4 QL8 QGz Q5I Qb7 Qhy QaH Qbh QajL Qg2 Qdu Qbx QfB QJ Qan Qaf QaA Qac QaJ QU Qae Qaa Q3F QN QT Qat QQ Qab.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition optional_tail:=after_account_mark(function_body guestFn_get_account_optional).

Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:=
(linked_account_reads s tx /\w2n heap_limit<=w2n key /\w2n key+20<=dimword 64) \/
heap_account_read initial s tx key.

Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:
state_frame t=state_frame s ->account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof.
intros Eq[(Linked & Lo & Hi)|Heap].
- left;exact(conj(account_reads_frame s t tx Eq Linked)(conj Lo Hi)).
- right;exact(heap_account_read_frame phase s t tx key Eq Heap).
Qed.

Lemma account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables [(Linked & Lo & Hi)|Heap] Map Key Run.
- destruct(high_account_read_mark s t bs pl rows n bo arr tx log builder msg fence first key
Tables Linked Lo Hi Map Key Run)as(Next & Reads).
split;[exact Next|intros _;left;auto].
- destruct(heap_account_read_mark phase s t bs pl rows n bo arr tx log builder msg fence first key
Tables Heap Map Key Run)as(Next & Reads).
split;[exact Next|intros ->;right;exact Reads].
Qed.

Definition returning_witness_read_cell {F} root(start:state 64 F)a:Prop:=
forall s t value,reached root start after_block_read s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.

Theorem returning_block_lookup_high {F} root(start s t:state 64 F)target ret a bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start block_lookup_tail s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")target ->scratchStart<=w2n a ->
returning_witness_read_cell root start a ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Visit Tables Key Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t target ret Visit (proj1 Ms)Key Run)
as[Same|(mark & marked & before & done_ & value & AtMark & Entry & K & Mark & Next & _ & AtWitness & Read & Exit)].
- exact(f_equal(fun x=>memory x a)Same).
- pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Rm.
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(block_read_mark_high mark marked bs pl rows n bo arr tx log builder msg fence first value Rm Mm Mark a Above)as Keep.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
change(memory done_ a=memory mark a).
rewrite(Witness before done_ ret AtWitness Read).
change(memory(state_frame before)a=memory mark a);rewrite Next;exact Keep.
Qed.

Lemma account_mark_keeps_bindings {F}(s t:state 64 F)key:
has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
has_word t(strlit "addr")key.
Proof.
intros Addr Run.
destruct(returning_local_call s t None _ _ Run)as(body & ls & rt & value & last & Entry & Eval & Exit & Bind).
unfold has_word;rewrite Bind;exact Addr.
Qed.

Theorem returning_optional_account_high {F} root(start s t:state 64 F)key ret a bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
account_key_phase true s tx key ->has_word s(strlit "addr")key ->
scratchStart<=w2n a ->returning_witness_read_cell root start a ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Visit Tables Phase Addr Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail s t ret
eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(transaction_read_mark_high s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl) Ms Addr Mark a Above)as FirstMark.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- rewrite <-FirstMark;exact(f_equal(fun x=>memory x a)Same).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
pose proof(transaction_read_mark_high mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Rm (or_introl eq_refl)Mm AddrM MarkM a Above)as SecondMark.
pose proof(returning_block_lookup_high root start marked last key value a bs pl rows n bo arr tx log builder msg fence first
Map AtBlock Rmark (account_mark_keeps_bindings mark marked key AddrM MarkM)Above Witness Read)as Block.
rewrite <-FirstMark;change(memory(state_frame t)a=memory(state_frame u)a).
rewrite Exit,<-Entry;change(memory last a=memory mark a).
rewrite Block,SecondMark;reflexivity.
Qed.
End Qp3.

Module QapL.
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
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qan Qbt.
Import Qae QwG QJc QJy Qg0 Qd4 Qaw QaJ Qcg Qar Qam Qbn Qca QaK.
Import Qa3 Qb8 Qbe QaH Qalg QbL QL5 Qeh QaS Qa2 QaX.
Import QlT Qalz.
Open Scope N_scope.
Import Qto QAc QaQ.

 
Theorem owning_member_after_set {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop) o row r hp stop:
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
reusable_instance_ready s hp r -> reusable_instance_ready t stop r ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall base bytes addr,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp ->
table_outside_segment base bytes(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->contained_word base bytes addr ->memory t addr=memory s addr) ->
runtime_tables_owning t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros (h & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) BsR TxR MsgR Member Slot Hp Ptr Ast (Le & Lim) Ready New Dom Byte Bg Tg Writes.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & actual & post & ListEq & Bind);pose proof Bind as((_ & Field) & Sz & Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply reusable_address_unique;[exact Ready|exact Actual|congruence]);subst actual.
destruct(bounded_segment_member s t hp stop owns pre r post Group Unique Le Bounds Dom Byte Writes (proj2(proj2(proj2 New))))as(Kept & W).
split;[|exact W];rewrite <-ListEq in Kept,Unique.
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,old,fresh,warm.
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0 [<-|[<-|[]]];vm_compute;discriminate.
* split;[exact Kept|split;[exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.

Theorem owning_relocated_member_after_set {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop) o row r hp stop ns ord:
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
reusable_instance_ready s hp r -> reusable_instance_ready t stop (relocated_row r hp ns ord) ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall base bytes addr,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp ->
table_outside_segment base bytes(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->contained_word base bytes addr ->memory t addr=memory s addr) ->
runtime_tables_owning t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros (h & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) BsR TxR MsgR Member Slot Hp Ptr Ast (Le & Lim) Ready New Dom Byte Bg Tg Writes.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & actual & post & ListEq & Bind);pose proof Bind as((_ & Field) & Sz & Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply reusable_address_unique;[exact Ready|exact Actual|congruence]);subst actual.
destruct(relocated_segment_member s t hp stop owns pre r post ns ord Group Unique Le Bounds Dom Byte Writes New)as(Kept & W).
split;[|exact W].
set(move:=relocate_member r hp ns ord).
assert(Fixed:forall l,~List.In(table_address r)(map table_address l) ->map move l=l).
{ intros l;induction l as[|x xs IH];cbn[map];[reflexivity|]. intro No;rewrite IH by(intro I;apply No;right;exact I).
unfold move,relocate_member;destruct(classical_dec _)as[E|D];[exfalso;apply No;left;exact E|reflexivity]. }
assert(No:~List.In(table_address r)(map table_address pre++map table_address post)).
{ rewrite map_app in Unique;cbn[map]in Unique;exact(List.NoDup_remove_2 _ _ _ Unique). }
assert(Changed:map move((old++fresh)++warm)=pre++relocated_row r hp ns ord::post).
{ rewrite ListEq,map_app;cbn[map];rewrite (Fixed pre),(Fixed post) by(intro I;apply No;apply in_or_app;auto).
unfold move,relocate_member;destruct(classical_dec _)as[_|D];congruence. }
rewrite <-Changed,!map_app in Kept;rewrite <-ListEq in Unique.
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,(map move old),(map move fresh),(map move warm).
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|apply relocate_member_bindings;exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|apply relocate_member_bindings;exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|apply relocate_member_bindings;exact Warm].
intros row0 [<-|[<-|[]]];vm_compute;discriminate.
* split;[exact Kept|split;[rewrite <-!map_app,map_map;change(List.NoDup(map (fun q=>table_address(move q))((old++fresh)++warm)));replace (map (fun q=>table_address(move q))((old++fresh)++warm)) with (map table_address ((old++fresh)++warm)) by(apply map_ext;intro q;symmetry;apply relocate_member_address);exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
End QapL.

Module Qap2.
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
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qan Qbt.
Import Qae QwG QJc QJy Qg0 Qd4 Qaw QaJ Qcg Qar Qam Qbn Qca QaK.
Import Qa3 Qb8 Qbe QaH Qalg QbL QL5 Qeh QaS Qa2 QaX.
Import QlT Qalz.
Import Qh6 QAc Qto QaiF Qoy Qadp Qke QeQ QeE.
Import Qpt.
Import QkB QalB Qalh QaiM.
Open Scope N_scope.
Import Qao1 QapL QaQ.

 
Theorem owning_read_set_result_with_post {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop) o row r hp key value ret (post:word 64->table_instance->Prop):
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
( (truncate_row t hp r /\forall stop,w2n hp<=w2n stop ->post stop r) \/exists ns ord stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
post stop target /\table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_tables_owning t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Cases M T K V Run.
pose proof(proj1 R)as Ready.
pose proof(reusable_set_segment s t hp r key value ret Ready H Limit M T K V Run)as Keep.
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(Keys & stop & Ptr & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct Cases as[(Same & SamePost)|(ns & ord & stop2 & Hp2 & _ & Grown & Post)].
- pose proof(widen_truncate_row t hp stop r (proj1 Span) Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[exact(SamePost stop (proj1 Span))|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]]].
exact(owning_member_after_set s t bs tx msg fence first owns o row r hp stop Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready (proj1 New) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a (proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[exact Post|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]]].
exact(owning_relocated_member_after_set s t bs tx msg fence first owns o row r hp stop ns ord Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready (proj1 Grown) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a (proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
Qed.
End Qap2.

Module QJI.
Import Qj3.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU QeS.
Import Qfl Qb8.
Import Qhn.

Import QoA.
Import Qco.
Import QamG.
Import Qapq Qgh Qqq QbE Qaq.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU QZ QY.
Import QcH Qe9 Qft Qgi QhE Quq QcU.
Import QcV Qfd Qcs QaC Qm2 QmH QcF QeQ.
Import Qbx QaA QeY Qat Qqc Qi8.
Import Qj3 Qei QbI Qah QqC.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import Qg2 QaH QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.
Import QaX Qpt QJd Qb2 Qaw.
Import Qd4 QRD QX7.
Import Qsl.
Import Qy0.
Import asm.
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import Qlm QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad.
Import QaW Qc6 Qqu Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qah ProtectedGlobal Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qbt.
Import Qae QwG QJc QJy Qg0 Qd4 QaJ Qcg Qar Qam Qbn Qca QaK.
Import Qa3 Qb8 Qbe Qalg QbL QL5 Qeh QaS Qa2 QaX.
Import QlT Qalz.
Import Qh6 QAc Qto QaiF Qoy Qadp QeQ QeE.
Import Qpt.
Import QakQ.
Import QkB QalB Qalh.
Import QGJ Qaw.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Import Q81 QaiM Qaj3 QvA.
Import Parameters SourceSemantics.
Import QN QT QaQ Qjm QIV Qqk Qa2 Qaw QaS Qa3 Qlu QZ QaD QY QaH Qar QaX QaJ Qam Qad Qae Qg7 Qhw.
Import Qaj3 QalB QaiM Qalh Qao1 Qb2.
Open Scope N_scope.
Import QL8 QakQ QD4 QRD Qaaf Q81 Qao1 QJd Qg2 Qqy QapL Qap2.

 

Lemma owning_state_frame {F}(s t:state 64 F)bs tx msg fence first owns:
state_frame t=state_frame s ->runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros E G;apply(runtime_tables_heap_frame s t bs tx msg fence first owns G).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros k _;now rewrite(f_equal(@globals 64 F)E:globals t=globals s).
- intros a _;now rewrite(f_equal(@memory 64 F)E:memory t=memory s).
Qed.


Theorem owning_read_set_result {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop) o row r hp key value ret (post:word 64->table_instance->Prop):
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall stop,w2n hp<=w2n stop ->post stop r) ->
(truncate_row t hp r \/exists ns ord stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
post stop target /\table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_tables_owning t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field Ready Ptr Align Limit Keep Cases Map T K V Run.
apply(owning_read_set_result_with_post s t bs tx msg fence first owns
o row r hp key value ret post Tables BsR TxR MsgR Member Field Ready Ptr Align Limit);try assumption.
destruct Cases as[Same|Grown].
- left;exact(conj Same Keep).
- right;exact Grown.
Qed.

Theorem owning_heap_read_set {F}(first:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence firstmsg(owns:word 64->N->Prop) o row r hp key value ret:
runtime_tables_owning s bs tx msg fence firstmsg owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n firstmsg-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
heap_read_key first s hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
after_read_key first t stop target key /\table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_tables_owning t bs tx msg fence firstmsg owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
apply(owning_read_set_result s t bs pl rows n bo arr tx log builder msg fence firstmsg owns o row r hp key value ret (fun stop target=>after_read_key first t stop target key) Tables BsR TxR MsgR Member Field R H Al Limit);try assumption.
- intros stop Grow;destruct first;[left;destruct Rel as[Small|(After & Align & Top)];[now left|right;repeat split;try assumption;lia]|exact Logic.I].
- destruct first.
+ exact(relative_set_first_read s t hp r key (Word value) ret R H Al Limit Rel M T K V Run).
+ assert(Cases:truncate_row t hp r \/exists ns ord stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp ns ord)).
{ destruct Rel as[Pos|(Fresh & Q)].
- exact(public_set_relative_key s t hp r key (Word value)ret R H Al Limit Pos M T K V Run).
- exact(public_set_resident_frontier s t hp r key (Word value)ret (proj1 R) Fresh H Al Limit Q M T K V Run). }
destruct Cases as[Same|(ns & ord & stop & Hp & Ast & Done)];[now left|right;exists ns,ord,stop;exact(conj Hp(conj Ast(conj Done Logic.I)))].
Qed.

Theorem owning_supported_set {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop) o row r hp key value ret:
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_tables_owning t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
pose proof(proj1 R)as Ready;pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End & pos & idx & live & slots & Layout & _).
destruct(supported_query_separation s _ hp _ _ _ pos _ key _ _ Layout End Al Limit Rel)as(Sep & Fit).
pose proof(public_separated_key_frame s t hp r key value ret R H Limit Sep Fit M T K V Run)as Keep.
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(Keys & stop & Ptr & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct(public_set_supported_key s t hp r key (Word value) ret R H Al Limit Rel M T K V Run)as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- pose proof(widen_truncate_row t hp stop r (proj1 Span) Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]].
exact(owning_member_after_set s t bs tx msg fence first owns o row r hp stop Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready (proj1 New) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a(or_intror Bound))).
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]].
exact(owning_relocated_member_after_set s t bs tx msg fence first owns o row r hp stop ns ord Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready (proj1 Grown) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a(or_intror Bound))).
Qed.

Theorem owning_linked_transaction_read_mark {F}(s t:state 64 F) bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop) row name key item hp:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row tx_rows ->leaf_table_slot s tx(record_offset row)(table_address item) ->
heap_ptr_at s hp ->truncate_row s hp item ->
supported_set_key(table_address item)(array_order(table_arrays_at item))(array_capacity(table_arrays_at item))key hp(table_bytes item) ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
R t /\ (exists stop target,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\table_address target=table_address item /\table_bytes target=table_bytes item /\truncate_row t stop target) /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros R Tables BsR TxR MsgR Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
destruct(owning_supported_set en fin bs pl rows n bo arr tx log builder msg fence first owns transaction_fields row item hp key (n2w 1)ret
(owning_state_frame s en _ _ _ _ _ _ Entry Tables) BsR TxR MsgR Member Field (truncate_row_frame s en hp item Entry Row) Pe Al Limit Rel Me T Key V Body)
as(stop & target & Hp & Span & Addr & Size & Done & Tables' & Keep).
split;[eapply owning_state_frame;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Hp|exact(conj Span(conj Addr(conj Size(truncate_row_frame fin t stop target Exit Done))))]|].
intros base bytes addr O C;change(memory(state_frame t)addr=memory(state_frame s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.

Theorem owning_heap_transaction_read_mark {F}(initial:bool)(s t:state 64 F) bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop) row name key item hp:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row tx_rows ->leaf_table_slot s tx(record_offset row)(table_address item) ->
heap_ptr_at s hp ->truncate_row s hp item ->
heap_read_key initial s hp item key ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
R t /\ (exists stop target,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\after_read_key initial t stop target key /\table_address target=table_address item /\table_bytes target=table_bytes item /\truncate_row t stop target) /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros R Tables BsR TxR MsgR Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Pos:heap_read_key initial en hp item key)by(destruct initial;[exact Rel|exact(repeat_read_frame s en _ _ _ Entry Rel)]).
destruct(owning_heap_read_set initial en fin bs pl rows n bo arr tx log builder msg fence first owns transaction_fields row item hp key (n2w 1)ret
(owning_state_frame s en _ _ _ _ _ _ Entry Tables) BsR TxR MsgR Member Field (truncate_row_frame s en hp item Entry Row) Pe Al Limit Pos Me T Key V Body)
as(stop & target & Hp & Span & Post & Addr & Size & Done & Tables' & Keep).
split;[eapply owning_state_frame;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Hp|split;[exact Span|split;[destruct initial;[exact(repeat_read_frame fin t _ _ _ Exit Post)|exact Logic.I]|exact(conj Addr(conj Size(truncate_row_frame fin t stop target Exit Done)))]]]|].
intros base bytes addr O C;change(memory(state_frame t)addr=memory(state_frame s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.

Theorem owning_high_account_read_mark {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop) key:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->linked_account_reads s tx ->w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\linked_account_reads t tx.
Proof.
intros R Tables BsR TxR MsgR(hp & item & H & Slot & Row & Width) High Fit M Key Run.
destruct(owning_linked_transaction_read_mark s t bs pl rows n bo arr tx log builder msg fence first owns (Build_record_table 8 20 24 32) "addr" key item hp Tables BsR TxR MsgR (or_introl eq_refl) Slot H Row
ltac:(right;rewrite Width;auto) M Key Run)as(Rt & (stop & target & Hp & Span & Addr & Sz & Done) & Keep).
split;[exact Rt|exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Width))]]].
pose proof Tables as(h & old & fresh & warm & P & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold gas_cell in *;rewrite(Keep tx 72 _ TxR);[exact Slot|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.

Theorem owning_heap_account_read_mark {F}(initial:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop) key:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->heap_account_read initial s tx key ->
mapped s ->has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\(if initial then heap_account_read false t tx key else linked_account_reads t tx).
Proof.
intros R Tables BsR TxR MsgR(hp & item & H & Slot & Row & Width & Pos) M Key Run.
destruct(owning_heap_transaction_read_mark initial s t bs pl rows n bo arr tx log builder msg fence first owns (Build_record_table 8 20 24 32) "addr" key item hp Tables BsR TxR MsgR (or_introl eq_refl) Slot H Row
Pos M Key Run)as(Rt & (stop & target & Hp & Span & Post & Addr & Sz & Done) & Keep).
split;[exact Rt|].
assert(SlotT:leaf_table_slot t tx 8(table_address target)).
{
pose proof Tables as(h & old & fresh & warm & P & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold gas_cell in *;rewrite(Keep tx 72 _ TxR);[exact Slot|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
}
destruct initial;exists stop,target;[exact(conj Hp(conj SlotT(conj Done(conj(eq_trans Sz Width)Post))))|exact(conj Hp(conj SlotT(conj Done(eq_trans Sz Width))))].
Qed.

Theorem owning_account_mark_step {F} phase(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop) key:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables BsR TxR MsgR [(A & Hi & Fit)|H] M Key Run.
- destruct(owning_high_account_read_mark s t bs pl rows n bo arr tx log builder msg fence first owns key Tables BsR TxR MsgR A Hi Fit M Key Run)as(Rt & At).
split;[exact Rt|intros _;left;auto].
- destruct(owning_heap_account_read_mark phase s t bs pl rows n bo arr tx log builder msg fence first owns key Tables BsR TxR MsgR H M Key Run)as(Rt & Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
End QJI.

Module Qtl.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdu QaA Qb7 QT QU QL7 QLv Qgn QQ Qp3 QGz Qab Qg2 Qhy QJ Qac QaH QN QaJ QNv Qae.

Open Scope N_scope.

Definition account_block_key {F}(s:state 64 F)bs key:Prop:=
(linked_block_index s bs /\w2n heap_limit<=w2n key /\w2n key+20<=dimword 64) \/
heap_block_read s bs key.

Local Lemma account_block_key_frame {F}(s t:state 64 F)bs key:
state_frame t=state_frame s ->account_block_key s bs key ->account_block_key t bs key.
Proof.
intros Frame[(Linked & Lo & Hi)|Heap].
- left;exact(conj(block_index_frame s t bs Frame Linked)(conj Lo Hi)).
- right;exact(heap_block_read_frame s t bs key Frame Heap).
Qed.

Local Lemma account_mark_keeps_block_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
account_block_key s bs key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->account_block_key t bs key.
Proof.
intros Tables [(Linked & Lo & Hi)|Heap] Map Key Run.
- left;split;[|exact(conj Lo Hi)].
exact(transaction_read_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Linked (or_introl eq_refl)Map Key Run).
- right.
exact(transaction_read_keeps_heap_block s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Heap (or_introl eq_refl)Map Key Run).
Qed.

Definition returning_witness_tables {F} root(start:state 64 F)(R:state 64 F->Prop):Prop:=
forall en t value,reached root start after_block_read en ->R en ->
evaluate(after_block_read,en)=(Some(panSem.Return value),t) ->R t.

Theorem returning_block_lookup_tables {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start block_lookup_tail s ->
R s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start R ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(account_block_key_frame s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
exact(runtime_msg_state_frame done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit
(Witness before done_ ret AtWitness Tb Read)).
Qed.

Local Definition optional_tail:=after_account_mark(function_body guestFn_get_account_optional).

Theorem returning_optional_account_tables {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
R s ->account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start R ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(account_mark_keeps_block_key s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(runtime_msg_state_frame u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
pose proof(account_mark_keeps_block_key mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
exact(runtime_msg_state_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit
(returning_block_lookup_tables root start marked last key value bs pl rows n bo arr tx log
builder msg fence first Map AtBlock Rmark BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM)Witness Read)).
Qed.
End Qtl.

Module QIB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qaon QaA QT QU Qav Qap Qak QHp QQ Qab QbQ Qg2 Qac Qag QJ Qey QfB Qaa Qbh QaH QN Qha Qmk QG Qad Qbk Qae Qao.

Open Scope N_scope.

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem returning_account_frame input ctxt initial k root scope s t ret (R:state 64 HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start root scope ->
reached root scope(function_body guestFn_get_account)s ->
R s ->
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\aligned 3 hp /\w2n sponge_frontier<=w2n hp<=w2n heap_limit) ->
(forall u v hp next,R u ->table_heap_frame u v hp next ->R v) ->
(forall en last v,reached root scope optional_body en ->R en ->
evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start Root Visit Tables Same Heap Transfer Optional Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Visit))as Ms.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)optional_decl Lookup)as ->.
assert(Tm:R mid).
{ exact(Optional _ _ _ Read(Same s (set_locals ls(dec_clock s))eq_refl Tables)Get). }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:R b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached root scope empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(Heap b Tb)as(hp & Ptr & Align & Low & High).
destruct(returning_empty_account_heap_frame start b u hp Map (Qav.declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Root At)Ptr Align High Low Empty)as(next & Alloc & _).
exact(Transfer b u hp next Tb Alloc).
Qed.




Theorem returning_account_keeps_indexed_tables input ctxt initial k root scope s t ret bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun u=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start root scope ->
reached root scope(function_body guestFn_get_account)s ->
R s ->w2n sponge_frontier<=w2n bs ->
(forall en last v,reached root scope optional_body en ->R en ->
evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start R Root Visit Live Sponge Optional Run.
refine(returning_account_frame input ctxt initial k root scope s t ret R D Root Visit Live _ _ _ Optional Run).
- intros u v Frame;exact(indexed_transfer_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals HostMemory)Frame)(f_equal (@memaddrs 64 HostMemory)Frame)(f_equal (@be 64 HostMemory)Frame)).
- intros u Ready;destruct(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next (Tables & Indexes & Floor & Links).
exact(indexed_table_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Floor Links).
Qed.

Import Qam.

Theorem returning_account_keeps_indexed_tables_and_message input ctxt initial k root scope s t ret
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun u=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start root scope ->
reached root scope(function_body guestFn_get_account)s ->
R s ->w2n sponge_frontier<=w2n bs ->
(forall en last v,reached root scope optional_body en ->R en ->
evaluate(optional_body,en)=(Some(panSem.Return v),last) ->
R last /\forall a,contained_word msg 176 a ->memory last a=memory en a) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
R t /\forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros D start R Root Visit Live Sponge Optional Run.
set(P:=fun u=>R u /\forall a,contained_word msg 176 a ->memory u a=memory s a).
refine(returning_account_frame input ctxt initial k root scope s t ret P D Root Visit
(conj Live(fun _ _=>eq_refl))_ _ _ _ Run).
- intros u v Frame (Ready & Old);split.
+ exact(indexed_transfer_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals HostMemory)Frame)(f_equal (@memaddrs 64 HostMemory)Frame)
(f_equal (@be 64 HostMemory)Frame)Ready).
+ intros a Own;exact(eq_trans(f_equal(fun st=>memory st a)Frame)(Old a Own)).
- intros u (Ready & Old).
destruct(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next ((Tables & Indexes & Floor & Links) & Old)Frame;split.
+ exact(indexed_table_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Floor Links Frame).
+ intros a Own.
pose proof Tables as(cap & old & fresh & warm & Heap & _ & _ & _ & _ & _ & Msg & First & _).
pose proof(table_heap_before _ _ _ _ Frame)as Ptr.
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(Fit:w2n a+8<=w2n hp)by(unfold contained_word in Own;lia).
rewrite(table_older_words _ _ _ _ Frame a Fit);exact(Old a Own).
- intros en last v At (Ready & Old)Read.
destruct(Optional en last v At Ready Read)as(Next & Keep).
split;[exact Next|intros a Own;rewrite(Keep a Own);exact(Old a Own)].
Qed.
End QIB.

Module QTk.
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
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi ProtectedGlobal Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qan Qbt.
Import QwG QJc QJy Qg0 Qd4 Qaw Qar Qbn Qca QaK.
Import Qa3 Qb8 Qbe QaH Qalg QbL QL5 Qeh QaS Qa2 QaX.
Import QlT Qalz.
Import Qh6 QAc Qto QaiF Qoy Qadp Qke QeE.
Import Qpt.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam QZ QY.
Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH QcF QeQ.
Import Qbx QaA QeY Qat Qqc Qi8.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ.
Import QdO Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import QJy Qcg.
Import Quz Qbh.
Import QaX Qpt.
Import Qd4 QRD QX7.
Import Qsl.
Import Qy0.

Import Qdu Qaw Qa3 QY QT QU QZ QaD QQ Qat Qg2 Qac QaH QN Qam Qar QaJ Qad Qbe QaS Qb2 Qae.
Import Qj3 QL7 Qg0 Q81 QJd.
Import panSem.
Import Qdu QaA Qb7 QL7 QLv Qgn Qp3 QGz Qab Qg2 Qhy Qac QaH QaJ QNv.
Import Qj3.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import QeG.
Import Qev Qa2 Qar Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import QbU Qbd QeS Qdu.
Import QbN Qfl Qb8.
Import Qhn.
Import Qg0 Qbe.

Import Qco.
Import QamG.
Import Qapq QbE.
Import QakQ.
Import QkB QalB Qalh.
Import QGJ Qaw.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Import Q81 QaiM Qaj3 QvA.
Import Parameters SourceSemantics.
Import QN QT QaQ Qjm QIV Qqk Qa2 Qaw QaS Qa3 Qlu QZ QaD QY QaH Qar QaX QaJ Qam Qad Qae Qg7 Qhw.
Import Qaj3 QalB QaiM Qalh Qb2.
Import QL8 QakQ QD4 QRD Qaaf Q81 Qao1 QJd Qg2 Qqy QapL Qap2.
Open Scope N_scope.
Import QJI QJd Qgn QLv Qtl QNv Qg2.

 
Theorem owning_relative_set {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop) o row r hp key value ret:
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
relative_table_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_tables_owning t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
exact(owning_supported_set s t bs pl rows n bo arr tx log builder msg fence first owns o row r hp key value ret Tables BsR TxR MsgR Member Field R H Al Limit (or_introl Rel) M T K V Run).
Qed.

Theorem owning_high_block_read_mark {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop) key ret:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->linked_block_index s bs ->w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t /\linked_block_index t bs.
Proof.
intros R Tables BsR TxR MsgR(hp & item & Ptr & Slot & Row & Size) High Fit M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en bs 72=Word(table_address item))
by(change(gas_cell(state_frame en)bs 72=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(owning_supported_set en fin bs pl rows n bo arr tx log builder msg fence first owns block_fields account_index_table item hp key (n2w 1)rv
(owning_state_frame s en _ _ _ _ _ _ Entry Tables) BsR TxR MsgR Member Field (truncate_row_frame s en hp item Entry Row) Pe Al Limit ltac:(right;rewrite Size;auto) Me T Key V Body)
as(stop & target & Hp & Span & Addr & Sz & Done & Rt & Keep).
split;[eapply owning_state_frame;[exact Exit|exact Rt]|].
apply(block_index_frame fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(state_frame en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold gas_cell in *;rewrite(Keep bs 80 _ BsR).
- change(memory(state_frame en)(bs+n2w 72)%w=Word(table_address item));rewrite Entry;exact Slot.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem owning_heap_block_read_mark {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop) key ret:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->heap_block_read s bs key ->
mapped s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t.
Proof.
intros R Tables BsR TxR MsgR(hp & item & Ptr & Slot & Row & Size & Pos) M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en bs 72=Word(table_address item))
by(change(gas_cell(state_frame en)bs 72=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(owning_relative_set en fin bs pl rows n bo arr tx log builder msg fence first owns block_fields account_index_table item hp key (n2w 1)rv
(owning_state_frame s en _ _ _ _ _ _ Entry Tables) BsR TxR MsgR Member Field (truncate_row_frame s en hp item Entry Row) Pe Al Limit Pos Me T Key V Body)
as(stop & target & Hp & Span & Addr & Sz & Done & Rt & Keep).
eapply owning_state_frame;[exact Exit|exact Rt].
Qed.

Lemma account_block_key_frame_k {F}(s t:state 64 F)bs key:
state_frame t=state_frame s ->account_block_key s bs key ->account_block_key t bs key.
Proof.
intros Frame[(Linked & Lo & Hi)|Heap].
- left;exact(conj(block_index_frame s t bs Frame Linked)(conj Lo Hi)).
- right;exact(heap_block_read_frame s t bs key Frame Heap).
Qed.

Lemma mark_keeps_block_key_k {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
account_block_key s bs key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->account_block_key t bs key.
Proof.
intros Tables [(Linked & Lo & Hi)|Heap] Map Key Run.
- left;split;[|exact(conj Lo Hi)].
exact(transaction_read_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Linked (or_introl eq_refl)Map Key Run).
- right.
exact(transaction_read_keeps_heap_block s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Heap (or_introl eq_refl)Map Key Run).
Qed.

 
Theorem dual_block_lookup_tables {F} root(start s t:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t /\RO t.
Proof.
intros RM RO Map Visit Tables TablesO BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(conj(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(owning_state_frame s t _ _ _ _ _ _ Frame TablesO)).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(owning_state_frame s mark _ _ _ _ _ _ Entry TablesO)as TmO.
assert(Tz:RM marked /\RO marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- split;[exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(owning_high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(owning_heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
destruct Tz as(Tz & TzO).
pose proof(runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(owning_state_frame marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb TbO)Read)as(Wd & WdO).
exact(conj(runtime_msg_state_frame done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(owning_state_frame done_ t _ _ _ _ _ _ Exit WdO)).
Qed.

Local Definition optional_tail:=after_account_mark(function_body guestFn_get_account_optional).
 
Theorem dual_optional_account_tables {F} root(start s t:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t.
Proof.
intros RM RO Map Visit Tables TablesO BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
destruct(owning_account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO & _).
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(conj(runtime_msg_state_frame u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(owning_state_frame u t _ _ _ _ _ _ Same RuO)).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(owning_state_frame u mark _ _ _ _ _ _ Entry RuO)as RmO.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
destruct(owning_account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(RmarkO & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
destruct(dual_block_lookup_tables root start marked last key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO BsR TxR MsgR BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM)Witness Read)as(Lm & Lo).
exact(conj(runtime_msg_state_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(owning_state_frame last t _ _ _ _ _ _ Exit Lo)).
Qed.
End QTk.

Module Qxu.
Import Qb8 Qa3.
Import alignment.
Import Qbd Qbw Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw.
Import Qco.
Import Qam QaH Qeh Qjm.
Import Qbk.
Import words alignment.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qaon QaA QT QU Qav Qap Qak QHp QQ Qab QbQ Qg2 Qac Qag QJ Qey QfB Qaa Qbh QaH QN Qha Qmk QG Qad Qbk Qae Qao.
Import Qam.
Import asm.
Import QaF QaN Qqs Qg1 Qaj Qa1.
Import QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import Qlm QrZ Qb6 Qce Qu1 Qk3 Qbz Qa5 Qbs QeC Qeo QlS.
Import Qte.
Import Qu5 QvR Qv1 Qaa Qay QbE QdR Qfv Qak Qhe Qjl QbM Qqg QbS.
Import Qvn Qti.
Import QtV Qxo Qwt QvN.
Import QaW Qc6 Qqu Qkl Qct Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi ProtectedGlobal.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.

Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qan Qbt.
Import QwG QJc Qbn Qca QaK.
Import Qb8 Qalg QbL QL5 Qeh Qa2.
Import QlT Qalz.
Import Qh6 QAc Qto QaiF Qoy Qadp Qke QeE.

Import QJ QG Qbw Qb9 Qeb.
Import QcH Qe9 Qft Qgi QhE Quq QcU.
Import QcV Qfd Qcs QaC Qm2 QmH QcF QeQ.
Import Qbx QaA QeY Qqc Qi8.
Import Qei QbI Qah QqC.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ.
Import QdO Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import QJy Qcg.
Import Quz Qbh.
Import QaX Qpt.
Import Qd4 QRD QX7.
Import Qsl.
Import Qy0.

Import Qdu Qaw Qa3 QY QT QU QZ QaD QQ Qat Qg2 Qac QaH QN Qam Qar QaJ Qad Qbe QaS Qb2 Qae.
Import Qj3 QL7 Qg0 Q81 QJd.
Import panSem.
Import QaA QT QU QQ Qp3 Qab QJ Qac QN QaJ Qae.
Import Qj3.
Import QaX QeE QgC QbI Qam.
Import QbU Qbd QeS Qdu.
Import QbN Qfl Qb8.
Import Qhn.
Import Qg0 Qbe.

Import QamG.
Import Qapq QbE.
Import QakQ.
Import QkB QalB Qalh.
Import QGJ Qaw.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Import Q81 QaiM Qaj3 QvA.
Import Parameters SourceSemantics.
Import QN QT QaQ Qjm QIV Qqk Qa2 Qaw QaS Qa3 Qlu QZ QaD QY QaH Qar QaX QaJ Qam Qad Qae Qg7 Qhw.
Import Qaj3 QalB QaiM Qalh Qb2.
Import QL8 QakQ QD4 QRD Qaaf Q81 Qao1 Qqy QapL Qap2.
Import QJI QJd Qgn QLv Qtl QNv Qg2.
Open Scope N_scope.
Import Qbh Qbk QIB QTk QJI.

Lemma owning_message_frame {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop) hp stop:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Limit);apply Keep;lia.
Qed.
Lemma owning_heap_frame {F}(s t:state 64 F)bs tx msg fence first owns hp stop:
runtime_tables_owning s bs tx msg fence first owns ->table_heap_frame s t hp stop ->runtime_tables_owning t bs tx msg fence first owns.
Proof. intros G [H E A Span B T D By W];exact(owning_message_frame s t bs tx msg fence first owns hp stop G H E A Span B T D By W). Qed.

 
End Qxu.

Module QapM.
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
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import Qg2 QaH QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.
Import QaX Qpt Qb2.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL Qke QJd Qto Qd4 Qa2.
Import Qgn Qa3.
Import QD4.
Import Qaqe.
Import QkB Qaw.
Theorem block_read_mark_owned {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready & Apart).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bounds b len Own)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(reusable_set_segment en fin hp item key (n2w 1) rv Re Ptr Lim Me T K V Body b len a Low Size End (proj1(apart_as_segments _ _)Apart b len Own)Cell).
Qed.
End QapM.

Module QNF.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaw Qa3 Qb8 Qbd Qbh QaH Qam Qar QaJ Qad Qbe QaS Qae.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb7 QcC Qah Qav Qap Qak Qc2 QaO Qaqv Qe6 QQ Qcc Qai Qaf Qan QJ Qcf QFH QaH QN Qha QG Qad Qfl Qiq Qe4 Qae Qfk.
Import Qam.
Import words.
Import panLang.
Import SourceSemantics.
Import QJx Qb7 QT Qah QaV Qbb Qic Qbr Qcc QcO Qaf QJ QhX QN QG QkX Qhc.
Import QO6.
Import Qb8 Qa3.
Import alignment.
Import Qbd Qbw Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw.
Import Qco.
Import Qam QaH Qeh Qjm.
Import Qbk.
Import Ast HostMemory.
Import Qaon QaA QT QU Qav Qap Qak QHp QQ Qab QbQ Qg2 Qac Qag QJ Qey QfB Qaa Qbh QaH QN Qha Qmk QG Qad Qbk Qae Qao.
Import asm.
Import QaF QaN Qqs Qg1 Qaj Qa1.
Import QhI Qc7 QbD Qrm QuR.
Import Qko Qhj QaI Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import Qlm QrZ Qb6 Qce Qu1 Qk3 Qbz Qa5 Qbs QeC Qeo QlS.
Import Qte.
Import Qu5 QvR Qv1 Qaa Qay QdR Qfv Qak Qhe Qjl QbM Qqg QbS.
Import Qvn Qti.
Import QtV Qxo Qwt QvN.
Import QaW Qc6 Qqu Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi ProtectedGlobal.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.

Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qbt.
Import QwG QJc Qbn Qca QaK.
Import Qalg QbL QL5 Qeh Qa2.
Import QlT Qalz.
Import Qh6 QAc Qto QaiF Qoy Qadp.

Import QG Qbw Qb9 Qeb.
Import QcH Qe9 Qft Qgi QhE Quq QcU.
Import QcV Qfd Qcs QaC Qm2 QmH QcF QeQ.
Import QeY Qqc Qi8.
Import Qei Qah QqC.
Import Qfi Qa0 Qhp Qtn QcZ.
Import QdO Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf QcS QqR Qcz Qbp QfB.
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QXb.
Import QvX.
Import Qcq Qsp Q2y.
Import QJy Qcg.
Import Quz.
Import Qpt.
Import Qd4 QRD QX7.



Import Qa3 QY QZ QaD Qat Qar Qad QaS Qb2.
Import QJd.
Import QaA QT QU QQ Qp3 Qab QJ Qac QN QaJ Qae.
Import Qj3.
Import QaX QeE QgC QbI Qam.
Import QbU Qbd QeS Qdu.
Import QbN Qfl Qb8.
Import Qhn.
Import Qg0 Qbe.

Import QamG.
Import Qapq QbE.
Import QakQ.
Import QkB QalB Qalh.
Import QGJ Qaw.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Import Q81 QaiM Qaj3 QvA.
Import Parameters SourceSemantics.
Import QN QT QaQ Qjm QIV Qqk Qa2 Qaw QaS Qa3 Qlu QZ QaD QY QaH Qar QaX QaJ Qam Qad Qae Qg7 Qhw.
Import Qaj3 QalB QaiM Qalh Qb2.
Import QL8 QakQ QD4 QRD Qaaf Q81 Qao1 Qqy QapL Qap2.
Import QJd Qgn QLv Qtl QNv Qg2.
Import Qbh Qbk QIB QTk QJI.
Import extra.
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO.
Import Qg5 Qe9 QeQ.
Import Qj9 QdT.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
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
Import Qw4 Qbu Qb6 QwF Qeo QaL QbT Qay QbW.
Import Qww Qdc QdH Qbb Qap Qab QcI QaP.
Import QdU Qanb QcW.
Import QapJ Qnv Qnl Qm0.
Import QrM.
Import Qsi QhX Qcc Qaqd Qhc.
Open Scope N_scope.
Import QcP.
Import QFH QFw QGZ QJx Qxu QTk.

Lemma owning_block_heap_frame {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop) hp stop:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) P88 Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
destruct(proj1 Gr r I)as((Base & Width & Wide & Rep) & Sep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(FloorB & Size & Limit).
specialize(Sep _ _ b len P88 Seg);unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia.
Qed.

 
Lemma witness_dual input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
returning_witness_tables(function_body guestFn_get_account)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm & Ro) Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
exact(owning_block_heap_frame en last bs tx msg fence first owns hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep).
Qed.
End QNF.

Module Qakw.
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
Import QHA.
Import Qag9 Qcs Qfd QqC Qamq Qa5 Qbs QacN QpL Qapf QhK QaoQ.
Import Qcc Qfk Qe4 Qb7 Qabs QaG.
Import Qqf QfH QaEQ Qad Qai QaCp Qwh QrU Qae.
Local Opaque guestAst guest_table evaluate.
Theorem witness_high_cell input ctxt s0 k en st last rv nib addr base sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start dispatch_body en ->reached dispatch_body en after_block_read st ->
scratchStart<=w2n addr ->heap_ptr_at st base ->w2n base<=w2n heap_limit ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Sub Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root Sub))as C.
apply(witness_word_kept st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold witness_writer in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof(reached_trans _ _ _ _ _ _ Sub At)as Visit.
+ refine(dispatch_hash_invocation_frame start en u t site xs b ls rt r M Base Root Visit Here Enter E Flow (word_points_to addr (memory st addr)) _ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+ pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=initialized_lane_room start u site xs _ ls rt M Base All Here Enter).
assert(Mark:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mark)as ->.
pose proof(reached_exit_clock _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(witness_decoder_arenas start st u base lower M Base U Saved (reached_trans _ _ _ _ _ _ Root Sub) Hp Fit At ltac:(lia))as(hp & fp & sc & Ptr & Ord & _).
assert(Arenas:decoder_entry_room(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_ & S);rewrite(witness_decoder_scratch_pointer st u C At),Sp in S;injection S as <-;exact Cap. }
assert(Fields:decoder_record_sites(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=guest_table) by exact(path_code _ _ (proj1 M) _ _ All).
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(initialized_decoder_field_width start u field_state decode_call xs _ ls rt i e val (proj1 M)
(installed_root_constants input ctxt s0 k D) All Here Enter Seen Read). }
unfold tracked_word in *;rewrite(decoder_entry_frame start u t decode_call xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(reached_keeps_key nibble_key ws_member (proj1 witness_nibble_key) _ _ _ _ C (proj2 witness_nibble_key) At))as G.
apply(witness_nibble_frame st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qakw.

Module QacQ.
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
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import Qg2 QaH QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.
Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL QkB QJd Qto Qd4 Qa2.
Import Qgn Qa3.
Import QD4.
Import Qaqe.
Import Qke.
Theorem block_read_mark_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k setter_layout_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
exists stop,heap_ptr_at t stop /\w2n stop<=w2n heap_limit.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(setter_layout_globals en fin hp rv Me Ptr Al Lim Body)as(Gl & stop & Hp & _ & _ & Fit).
split.
- intros k In;change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals(state_frame s))k);rewrite Exit,<-Entry;exact(Gl k In).
- exists stop;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Hp|exact Fit].
Qed.
End QacQ.

Module Qaqi.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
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
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import Qco.
Import QFh QyR Qe4 Qfk Q4I QhK Qfa Qam.
Import QFw QaH Qgn Qy0 Qsl Qg2.
Import QD4 QhL Qali QanP.
Import Qakw QajL QacQ Qke.
Local Opaque guestAst guest_table evaluate.
Import QP5.
Theorem reached_initialized_block_lookup_high_cell {scope:prog 64} input ctxt s0 k sys en st last target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en block_lookup_tail st ->
runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first ->has_word st(strlit "addr")target ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Sys Active Site Tables Key Sp Cap Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Active)as Root.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Key Run)
as[Eq|(m & fin & before & done_ & v & AtMark & Entry & K & Mark & Next & _ & AtW & Read & Exit)].
- exact(f_equal(fun s=>memory s addr)Eq).
- pose proof(runtime_msg_state_frame st m _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped m)by(change(mapped(state_frame m));rewrite Entry;exact Ms).
pose proof(block_read_mark_high m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark addr Floor)as MarkHigh.
destruct(block_read_mark_layout m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl & h & H & Fit).
assert(Hb:heap_ptr_at before h)by(change(heap_ptr_at(state_frame before)h);rewrite Next;exact H).
assert(G:forall k,List.In k setter_layout_keys ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(state_frame before))key=FLOOKUP(globals(state_frame st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof(reached_trans _ _ _ _ _ _ Active AtW)as Wsys.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read before D Sys Wsys)as(owner & nib & B & Nib & Nlo).
pose proof Tables as(hp & old & fresh & warm & Hp & Al & Lim & BsFit & TxFit & F0 & F1 & First & BG & _).
rewrite(G (strlit "bs") (or_introl eq_refl)),BG in B;injection B as <-.
pose proof(reached_return_time _ _ _ _ Wsys)as Time;rewrite Read in Time;cbn[snd]in Time.
assert(S:FLOOKUP(globals before)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G;[exact Sp|unfold setter_layout_keys;cbn[List.map List.In];tauto]).
pose proof(reached_witness_high_cell input ctxt s0 k before done_ rv nib addr h sp lower D (reached_trans _ _ _ _ _ _ Root AtW) Floor Hb Fit S Cap U P ltac:(lia) Nib ltac:(change(w2n heap_limit)with scratchStart in Lim;lia) Read)as W.
change(memory(state_frame last)addr=memory(state_frame st)addr);rewrite Exit,<-Entry;change(memory done_ addr=memory m addr).
rewrite W;change(memory(state_frame before)addr=memory m addr);rewrite Next;exact MarkHigh.
Qed.
End Qaqi.

Module QamW.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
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
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import Qco.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Local Opaque guestAst guest_table evaluate.
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:=
(linked_account_reads s tx /\w2n heap_limit<=w2n key /\w2n key+20<=dimword 64) \/heap_account_read initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:state_frame t=state_frame s ->
account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof. intros E[(A & Hi & Fit)|H];[left;exact(conj(account_reads_frame s t tx E A)(conj Hi Fit))|right;exact(heap_account_read_frame phase s t tx key E H)]. Qed.
Theorem account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables [(A & Hi & Fit)|H] M Key Run.
- destruct(high_account_read_mark s t bs pl rows n bo arr tx log builder msg fence first key Tables A Hi Fit M Key Run)as(Rt & At).
split;[exact Rt|intros _;left;auto].
- destruct(heap_account_read_mark phase s t bs pl rows n bo arr tx log builder msg fence first key Tables H M Key Run)as(Rt & Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
Import QP5 Qaqi.
Theorem reached_optional_account_high_cell {scope:prog 64} input ctxt s0 k sys en mark after result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys scope en ->
reached scope en (after_account_mark(function_body guestFn_get_account_optional))after ->
runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->
mapped mark ->has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
memory result addr=memory mark addr.
Proof.
intros D start Sys Active After R Phase M Key Mark Sp Cap Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra & Next).
pose proof(transaction_read_mark_high mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark addr Floor)as H1.
pose proof(transaction_read_mark_layout mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")setter_layout_keys)by(unfold setter_layout_keys;cbn[List.map List.In];tauto).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Sys) Active) After)as Ma.
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- rewrite <-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm (account_key_phase_frame false after m tx target Fm (Next eq_refl)) M2 K2 Write)as(Rz & _).
pose proof(transaction_read_mark_high m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write addr Floor)as H2.
pose proof(transaction_read_mark_layout m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(state_frame m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(reached_initialized_block_lookup_high_cell input ctxt s0 k sys en z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Sz Cap Floor U P Time Read)as Hb.
rewrite <-H1;change(memory(state_frame result)addr=memory(state_frame after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End QamW.

Module QTK.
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
Import QcF QCy QF3.
Import Qa1 Qgz.
Import Q1i.
Import Qaep Qsy.
Import alignment.
Import QiW QVr Qaa6 QVG Qib Qjx.
Import QUn QafG Qt7 Qfz QlJ QlF QCy.
Import QIq QTt.
Lemma apart_unused_leaf {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n a) ->~internal_cells nodes next a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Dist & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & NodeRoom & _).
assert (Small:cap+2<dimword 64)by lia.
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:apart_insertion_layout pre tab keys nodes order pos size stride cap).
{ unfold apart_insertion_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(apart_constructed_leaf pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ix ltac:(lia) LayoutP Tail a Above Out Entry CountDist).
Qed.
End QTK.

Module QUr.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import Qpd.
Import QsT QagO Qi8.
Import Qsy Qdt Qbp QTK QIq QaG Qcz.
Definition first_table_writes (tab keys nodes order idx pos:word 64)(size stride:N):footprint:=fun a=>
(w2n keys+w2n idx*stride<w2n a+8 /\w2n a<w2n keys+w2n idx*stride+size) \/internal_cells nodes idx a \/a=order_slot order pos \/
exists i,List.In i [24;56;64] /\a=(tab+n2w i)%w.
Lemma first_insert_apart {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> writes_within(first_table_writes tab keys nodes order idx pos size stride)(memory s)(memory t).
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Run A L Call)as Shape.
cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(shaped_one val Shape)as(w & ->);lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail) as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put) as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate].
intros cell Apart;change(memory post cell=memory s cell);rewrite Else.
- apply(apart_unused_leaf entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call).
+ destruct(N.le_gt_cases(w2n cell+8)(w2n keys+w2n idx*stride));[now left|right;apply NNPP;intro No;apply Apart;left;lia].
+ intro X;apply Apart;right;now left.
+ intro X;apply Apart;right;right;now left.
+ intro X;apply Apart;right;right;right;exists 24;split;[cbn;auto|exact X].
+ intro X;apply Apart;right;right;right;exists 64;split;[cbn;auto|exact X].
- intro X;apply Apart;right;right;right;exists 56;split;[cbn;auto|exact X].
Qed.
Theorem empty_setter_apart {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> writes_within(first_table_writes tab keys nodes order idx pos size stride)(memory s)(memory t).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:apart_insertion_layout st0 tab keys nodes order pos size stride cap) by
(change(apart_insertion_layout z tab keys nodes order pos size stride cap);unfold apart_insertion_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
intros cell Apart;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(first_insert_apart st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R cell Apart).
Qed.
End QUr.

Module QsK.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import Qpd.
Import QsT QagO Qi8.
Import Qsy Qdt Qbp QTK QIq Qcz.
Import QUr QTt Qai8 Qam QaG Qat.
Import Parameters.
Definition scratch_table_order (tab keys nodes ord parent:word 64) stride cap:=
scratchStart<=w2n ord /\ w2n ord+(cap+1)*8<=w2n nodes /\w2n nodes+(cap+1)*32<=w2n keys /\
w2n keys+(cap+1)*stride<=w2n tab /\w2n tab+88<=w2n parent.
Lemma reverse_array_separation tab keys nodes ord parent stride cap:
scratch_table_order tab keys nodes ord parent stride cap ->
distinct_leaf_arrays tab nodes ord cap /\segment_apart tab 88 keys ((cap+1)*stride).
Proof. intros(_ & O & N & K & H);pose proof(w2n_lt parent);unfold distinct_leaf_arrays,segment_apart;repeat split;lia. Qed.
Lemma scratch_set_writes_inside tab keys nodes ord parent idx pos size stride cap:
scratch_table_order tab keys nodes ord parent stride cap ->w2n idx<=cap ->w2n pos<=cap ->size<=stride ->
forall a,first_table_writes tab keys nodes ord idx pos size stride a ->
scratchStart<w2n a+8 /\w2n a<w2n parent.
Proof.
intros(Low & O & N & K & H) I J Len a [Copy|[Node|[->|(i & In & ->)]]];pose proof(w2n_lt parent)as Big.
- split;nia.
- destruct Node as(i & In & ->);assert(Small:i<=24)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Fit:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(bounded_node_field _ _ _ cap),Fit by(try rewrite Fit;lia);lia.
- rewrite order_slot_offset,frame_slot_offset by lia;lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia.
Qed.
Theorem scratch_first_union_frame {F}(s t:state 64 F)tab keys nodes ord parent idx pos key value ret cap:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
scratch_table_order tab keys nodes ord parent 24 cap ->
root_known_empty s tab ->node_header s tab(n2w 0)idx cap 24 ->w2n idx<=cap ->w2n pos<cap ->
leaf_table_slot s tab 0(n2w 20) ->leaf_table_slot s tab 8(n2w 24) ->leaf_table_slot s tab 32 keys ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 24 pos ->leaf_table_slot s tab 48 ord ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall P:footprint,(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->
exists W,disjoint_cells P W /\writes_within W (memory s)(memory t).
Proof.
intros M T Key V Layout Root Head I J Len Str Keys Nodes Count Ord Run P Band.
exists(first_table_writes tab keys nodes ord idx pos 20 24);split.
- intros a Read W;destruct(scratch_set_writes_inside tab keys nodes ord parent idx pos 20 24 cap Layout I ltac:(lia) ltac:(lia) a W);destruct(Band a Read);lia.
- apply(empty_setter_apart s t tab idx 20 24 keys nodes ord pos cap (panSem.Word value) ret M T V Root Head I J);[|exact Run].
destruct(reverse_array_separation _ _ _ _ _ _ _ Layout)as(Ranges & Apart);pose proof Layout as(_ & _ & _ & K & _).
unfold apart_insertion_layout;split;[exact Ranges|split;[exact Apart|]];repeat first[exact Len|exact Str|exact Keys|exact Nodes|exact Count|exact Ord|split|solve[change(dimword 64)with 18446744073709551616;lia]|solve[pose proof(w2n_lt tab);lia]|lia].
Qed.
End QsK.

Module QbzL.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import Qpd.
Import QsT QagO Qi8.
Import Qsy Qdt Qbp QTK QIq QaG Qcz.
Import QTt Q3W QfT Qai8.
Definition apart_singleton {F}(s:state 64 F) tab idx size stride keys nodes order pos cap:=
apart_insertion_layout s tab keys nodes order (pos+n2w 1)%w size stride cap /\
node_header s tab (n2w 0) (idx+n2w 1)%w cap stride /\gas_cell s tab 56=panSem.Word idx /\
valid_field s nodes idx 24 (n2w size*n2w 8)%w /\ memory s(order_slot order pos)=panSem.Word idx.
Lemma first_insert_apart_singleton {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> apart_singleton t tab idx size stride keys nodes order pos cap.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_apart_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Tag & Ord & -> & Gl & Hd & Lay).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail)as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put)as(_ & New & Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dom.
assert(Keep:forall off w,off<88 ->off<>56 ->leaf_table_slot z tab off w ->leaf_table_slot post tab off w).
{ intros off w B D [Valid Old];split;[rewrite Dom;exact Valid|unfold gas_cell;rewrite Else;[exact Old|]].
intro Eq;apply offset_equal in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
change(apart_singleton post tab idx size stride keys nodes order pos cap).
destruct Lay as(Ranges & Apart & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
destruct(distinct_leaf_addresses tab nodes order cap idx pos Ranges Ix ltac:(lia))as(NH & OH & _).
split;[unfold apart_insertion_layout;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split]|].
split;[intros off w Case;apply Keep;[destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Hd;exact Case]|].
split;[exact New|split].
- destruct Tag as(Link & In);split;[unfold node_link;rewrite Else;[exact Link|intro Eq;apply(NH 56(n2w 24)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact Eq]|rewrite Dom;exact In].
- rewrite Else;[exact Ord|intro Eq;apply(OH 56 ltac:(reflexivity));symmetry;exact Eq].
Qed.
Theorem empty_setter_apart_singleton {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> apart_singleton t tab idx size stride keys nodes order pos cap.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:apart_insertion_layout st0 tab keys nodes order pos size stride cap) by
(change(apart_insertion_layout z tab keys nodes order pos size stride cap);unfold apart_insertion_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
exact(first_insert_apart_singleton st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End QbzL.

Module Qs6.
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
Import Qjp QbcB Qsy Qq8 QdA Qdt QY QZ Qad QQ QU QaG QN QT QaD QIq QTK QcV.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition seg_apart(a base:word 64) len:=w2n a+8<=w2n base \/w2n base+len<=w2n a.
Definition table_apart(a tab keys nodes order:word 64) stride cap:=
seg_apart a tab 88 /\seg_apart a keys((cap+1)*stride) /\seg_apart a nodes((cap+1)*32) /\seg_apart a order((cap+1)*8).
Definition table_room(tab keys nodes order:word 64) stride cap:=
w2n tab+88<=dimword 64 /\w2n keys+(cap+1)*stride<=dimword 64 /\w2n nodes+(cap+1)*32<=dimword 64 /\w2n order+(cap+1)*8<=dimword 64.
Lemma header_word_apart(a tab:word 64) off:off+8<=88 ->w2n tab+88<=dimword 64 ->seg_apart a tab 88 ->a<>(tab+n2w off)%w.
Proof.
intros O R S E;subst a;unfold seg_apart in S;rewrite frame_slot_offset in S by lia;lia.
Qed.
Lemma node_field_unsigned'(nodes i:word 64) cap off:w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->off<32 ->
w2n(node_field_word nodes i(n2w off))=w2n nodes+w2n i*32+off.
Proof.
intros R I O;change(dimword 64)with 18446744073709551616 in R.
unfold node_field_word,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 32)by lia;rewrite(N.mod_small off)by lia.
rewrite(N.mod_small(w2n i*32))by lia;rewrite(N.mod_small(w2n i*32+off))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma order_slot_unsigned'(order pos:word 64) cap:w2n order+(cap+1)*8<=dimword 64 ->w2n pos<=cap ->
w2n(order_slot order pos)=w2n order+w2n pos*8.
Proof.
intros R I;change(dimword 64)with 18446744073709551616 in R.
unfold order_slot,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 8)by lia;rewrite(N.mod_small(w2n pos*8))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma node_cell_apart(a nodes i:word 64) cap off:w2n i<=cap ->off+8<=32 ->w2n nodes+(cap+1)*32<=dimword 64 ->
seg_apart a nodes((cap+1)*32) ->a<>node_field_word nodes i(n2w off).
Proof. intros I O R S E;subst a;unfold seg_apart in S;rewrite(node_field_unsigned' nodes i cap off R I ltac:(lia))in S;lia. Qed.
Lemma internal_cells_apart(a nodes i:word 64) cap:w2n i<=cap ->w2n nodes+(cap+1)*32<=dimword 64 ->
seg_apart a nodes((cap+1)*32) ->~internal_cells nodes i a.
Proof. intros I R S(k & In & E);apply(node_cell_apart a nodes i cap k I ltac:(cbn in In;lia) R S E). Qed.
Lemma order_slot_apart(a order pos:word 64) cap:w2n pos<=cap ->w2n order+(cap+1)*8<=dimword 64 ->
seg_apart a order((cap+1)*8) ->a<>order_slot order pos.
Proof. intros I R S E;subst a;unfold seg_apart in S;rewrite(order_slot_unsigned' order pos cap R I)in S;lia. Qed.

 


 



 
Lemma new_leaf_apart {F}(s t:state 64 F)(tab next keys nodes order pos a:word 64) size stride cap value ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
table_room tab keys nodes order stride cap ->table_apart a tab keys nodes order stride cap ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout Run(R & Rk & Rn & Ro)(S & Sk & Sn & So).
pose proof Layout as(_ & _ & _ & Width & _).
assert(Mul:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
apply(apart_unused_leaf s t tab next size stride keys nodes order pos cap value ret M T V Head Ix P Layout Run).
- unfold seg_apart in Sk;destruct Sk as[L|H];[left;lia|right;lia].
- exact(internal_cells_apart a nodes next cap Ix Rn Sn).
- exact(order_slot_apart a order pos cap ltac:(lia) Ro So).
- exact(header_word_apart a tab 24 ltac:(lia) R S).
- exact(header_word_apart a tab 64 ltac:(lia) R S).
Qed.
End Qs6.

Module QbHL.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import Qpd.
Import QsT QagO Qi8.
Import Qsy Qdt Qbp QTK QIq Qcz.
Import QUr QTt Qai8 Qam QaG Qat.
Import Parameters.
Import QsK QSO QUF QbcB Q3W QbzL.
Definition outside_deletion (parent a:word 64):=w2n a+8<=scratchStart \/w2n parent<=w2n a.
Lemma scratch_write_excluded tab keys nodes ord parent idx pos a:
scratch_table_order tab keys nodes ord parent 24 4 ->w2n idx<=4 ->w2n pos<=4 ->outside_deletion parent a ->
~first_table_writes tab keys nodes ord idx pos 20 24 a.
Proof. intros L I J Outside W;destruct(scratch_set_writes_inside tab keys nodes ord parent idx pos 20 24 4 L I J ltac:(change(20<=24);lia) a W);unfold outside_deletion in Outside;lia. Qed.
Lemma scratch_relink_frame {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p ret:
scratch_table_order tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros L BI BL BN BP T Ns I Lf N P Run a Out.
destruct(insertion_relink_values s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w & _ & In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=4 ->List.In off [0;8;16;24] ->a<>node_field_word nodes i(n2w off)).
{ intros i off B O Eq;apply(scratch_write_excluded _ _ _ _ _ i i a L B B Out);right;left;exists off;auto. }
assert(Header:a<>(tab+n2w 56)%w).
{ intro Eq;apply(scratch_write_excluded _ _ _ _ _ p p a L BP BP Out);right;right;right;exists 56;split;[cbn;auto|exact Eq]. }
unfold relink_word_pairs in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try (symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=node_field_word nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption) ltac:(cbn;auto 6) Eq)end].
Qed.
End QbHL.

Module QcbD.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import Qpd.
Import QsT QagO Qi8.
Import Qsy Qdt Qbp QTK QIq Qcz.
Import QUr QTt Qai8 Qam QaG Qat.
Import Parameters.
Import QsK QSO QUF QbcB Q3W QbzL.
Import QbHL Qrs.
Theorem scratch_internal_split_frame {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p bit ret:
scratch_table_order tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->
unused_node_header s tab ni(n2w 4) ->leaf_table_slot s tab 40 nodes ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros Layout BI BL BN BP Head Ns Code T Bit L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(unused_internal_words entry z tab nodes ni (n2w 4) bit id Code eq_refl eq_refl Head BI Ns Call)as(-> & Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Keep:forall a,a<>(tab+n2w 64)%w ->~internal_cells nodes ni a ->memory z a=memory s a).
{ intros a D Out;rewrite Words,initialized_word_elsewhere by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply offset_equal in Eq;[discriminate|reflexivity|reflexivity].
- intros(off & In & Eq);destruct(reverse_array_separation _ _ _ _ _ _ _ Layout)as(Ranges & _).
apply(proj1(distinct_leaf_addresses _ _ _ _ ni ni Ranges BI BI)40(n2w off)ltac:(reflexivity));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(scratch_relink_frame pre fin tab keys nodes ord parent ni nl n p ret Layout BI BL BN BP Tp Read (bind_same _ _ _));try exact Tail;try exact Outside;try (apply bind_other;[discriminate|assumption]).
- change(memory z a=memory s a);apply Keep;intro Bad;apply(scratch_write_excluded _ _ _ _ _ ni ni a Layout BI BI Outside).
+ right;right;right;exists 64;split;[cbn;auto|exact Bad].
+ right;now left.
Qed.
End QcbD.

Module Q5j.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import Qpd.
Import QsT QagO Qi8.
Import Qsy Qdt Qbp QTK QIq Qcz.
Import QUr QTt Qai8 Qam QaG Qat.
Import Parameters.
Import QsK QSO QUF QbcB Q3W QbzL.
Import QbHL QcbD.
Theorem scratch_allocation_pair_frame {F}(s t:state 64 F) tab keys nodes ord parent bit value ret:
scratch_table_order tab keys nodes ord parent 24 4 ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")(n2w 1) ->has_word s(strlit "p")(n2w 0) ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros Region (Lay & Head & Root & Tag & Ord) M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(apart_insertion_layout s tab keys nodes ord(n2w 1)20 24 4)in Lay.
change(node_header s tab(n2w 0)(n2w 2)4 24)in Head.
assert(B:w2n(n2w 2:word 64)<=4)by(change(2<=4);lia).
assert(J:w2n(n2w 1:word 64)<4)by(change(1<4);lia).
destruct(in_capacity_apart_leaf_layout entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value id M eq_refl eq_refl Head B J Lay Call)as(_ & _ & -> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Alloc:unused_node_header pre tab(n2w 3)(n2w 4))by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(scratch_internal_split_frame pre fin tab keys nodes ord parent(n2w 3)(n2w 2)(n2w 1)(n2w 0)bit ret Region);try (change(3<=4);lia);try (change(2<=4);lia);try (change(1<=4);lia);try (change(0<=4);lia);try exact Alloc;try exact Ns;try exact Tail;try exact Outside;try apply bind_same;try (apply bind_other;[discriminate|assumption]).
exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- pose proof(scratch_write_excluded _ _ _ _ _ (n2w 2)(n2w 1)a Region B ltac:(change(1<=4);lia) Outside)as Out.
apply(apart_unused_leaf entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value _ M eq_refl eq_refl Head B J Lay Call).
+ destruct(N.le_gt_cases(w2n a+8)(w2n keys+w2n(n2w 2:word 64)*24));[now left|right;apply NNPP;intro No;apply Out;left;lia].
+ intro Hit;apply Out;right;now left.
+ intro Hit;apply Out;right;right;now left.
+ intro Hit;apply Out;right;right;right;exists 24;split;[cbn;auto|exact Hit].
+ intro Hit;apply Out;right;right;right;exists 64;split;[cbn;auto|exact Hit].
Qed.
End Q5j.

Module Qb3s.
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
Import QT QN QU QaU Qat Qkk QgX.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QHK Qaj QaC QaI QY Qa8 QaB QfS.
Definition scratch_cursors {F}(s:state 64 F)(fp sp:word 64):=
FLOOKUP(globals s)frame_key=Some(ValWord fp) /\ FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ w2n fp<=w2n sp.
Definition tracks_count {F} (need:bool) names p:=forall(s t:state 64 F) tab fp sp ret,
code s=guest_table ->scratch_cursors s fp sp ->has_word s(strlit "t")tab ->scalar_bindings names s ->
(need=true ->gas_cell s tab 24=panSem.Word(n2w 0)) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->gas_cell t tab 24=panSem.Word(n2w 0).
Lemma count_other {F} need names off e p:off<>n2w 24 ->scalar_field names e=true ->
@tracks_count F need names p -> @tracks_count F need names (Seq(Store(increment(strlit "t")off)e)p).
Proof.
intros Ne Sc Tail s t tab fp sp ret C A T V Z Run.
destruct(scalar_value _ _ _ Sc V)as(v & E).
destruct(single_store_tail _ _ _ _ _ _ _ _ (increment_eval _ _ _ _ T) E Run)as(u' & L & G & O & R').
 
assert(Cu:code u'=guest_table)by(pose proof(evaluate_code_invariant _ _ _ _ Run);pose proof(evaluate_code_invariant _ _ _ _ R');congruence).
apply(Tail u' t tab fp sp ret Cu);try exact R'.
- unfold scratch_cursors in *;rewrite G;exact A.
- unfold has_word;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intro N;unfold gas_cell;rewrite O;[apply Z,N|].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
Qed.
Lemma count_store {F} names p:@tracks_count F true names p ->
@tracks_count F false names (Seq(Store(increment(strlit "t")(n2w 24))(Const(n2w 0)))p).
Proof.
intros Tail s t tab fp sp ret C A T V _ Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & R).
destruct(stored_word s u _ (Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ _ T) eq_refl Put)as(_ & New & _).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & G).
apply(Tail u t tab fp sp ret (eq_trans(evaluate_code_invariant _ _ _ _ Put) C));try exact R.
- unfold scratch_cursors in *;rewrite G;exact A.
- unfold has_word;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intros _;exact New.
Qed.
Lemma count_alloc {F} need names k e p:k<>strlit "t" ->word_arg e=true ->
@tracks_count F need (k::names)p ->@tracks_count F need names (DecCall k One(strlit "scratch_alloc")[e]p).
Proof.
intros Diff Arg Tail s t tab fp sp ret C (Fp & Sp & Ord) T V Z Run.
destruct(scratch_scope _ _ _ _ _ _ _ _ C Fp Sp Ord Arg Run)as(u & last & ptr & bytes & _ & L & Mem & Cu & Gu & Low & _ & Mt & _ & R).
unfold gas_cell;rewrite Mt;apply(Tail u last tab fp ptr ret Cu);try exact R.
- unfold scratch_cursors;rewrite Gu,!FLOOKUP_UPDATE;auto.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence || exact T.
- intros key In;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[eexists;reflexivity|].
destruct In as[Eq|I];[congruence|apply V,I].
- intro H;unfold gas_cell;rewrite Mem;apply Z,H.
Qed.
Lemma count_ret {F} names:@tracks_count F true names (panLang.Return(Var Local(strlit "t"))).
Proof.
intros s t tab fp sp ret C A T V Z Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite T in Run;destruct (_<=?_) in Run;[injection Run as <- <-;apply Z;reflexivity|discriminate].
Qed.
Theorem scratch_fields_zero_count {F}:@tracks_count F false table_names table_fields.
Proof.
repeat first [apply count_store|apply count_other;[vm_compute;discriminate|reflexivity|]
|apply count_alloc;[discriminate|reflexivity|]|apply count_ret].
Qed.
End Qb3s.

Module QDi.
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
Import QT QN QU QaU Qat Qkk QgX.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QHK Qb3s QY Qaj.
Import Parameters.
Import QsK QaC QaI Qa8 QfS.
Definition deletion_header_words (keys nodes ord:word 64):list (N*word 64):=
[(0,n2w 20);(8,n2w 24);(16,n2w 4);(24,n2w 0);(32,keys);(40,nodes);(48,ord);(56,n2w 0);(64,n2w 1);(72,n2w 0);(80,n2w 4)].
Local Lemma effect_of_field {F}(s u:state 64 F)tab off rhs val:
has_word s(strlit "t")tab ->eval s rhs=Some(ValWord val) ->
evaluate(Store(increment(strlit "t")(n2w off))rhs,s)=(None,u) ->
forall i,i<88 ->off<88 ->gas_cell u tab i=if N.eq_dec i off then panSem.Word val else gas_cell s tab i.
Proof.
intros T V E i Small Off;destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ T) V E)as(_ & New & Rest).
destruct(N.eq_dec i off)as[->|Ne];[exact New|apply Rest;intro Eq;apply offset_equal in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Local Ltac resolve_local:=unfold has_word in *;cbn[eval extra.OPT_MMAP];repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:locals ?a=_ |-context[locals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac resolve_global:=repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:globals ?a=_ |-context[globals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac record_field tab offset value run previous_code next tail new_code effect:=
let put:=fresh "put" in let loc:=fresh "locals_after_store" in let gl:=fresh "globals_after_store" in
destruct(return_after_store _ _ _ _ _ _ run)as(next & put & tail);
lazymatch type of put with evaluate(Store _ ?rhs,?st)=_ =>
pose proof(effect_of_field st next tab offset rhs value ltac:(resolve_local) ltac:(resolve_local) put)as effect end;
destruct(store_keeps_bindings _ _ _ _ put)as(loc & gl);
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ put) previous_code)as new_code.
End QDi.

Module QCv.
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
Import QT QN QU QaU Qat Qkk QgX.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QHK Qb3s QY Qaj.
Import Parameters.
Import QsK QDi QcV QaD Qat QQ QZ QaI QdA.
Definition fresh_scratch_deletion {F}(s:state 64 F)tab parent:=
exists keys nodes ord,scratch_table_order tab keys nodes ord parent 24 4 /\
forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell s tab i=panSem.Word w.
End QCv.

Module QVu.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import Qpd.
Import QsT QagO Qi8.
Import Qsy Qdt Qbp QTK QIq Qcz.
Import QUr QTt Qai8 Qam QaG Qat.
Import Parameters.
Import QCv QDi QsK Qbec Qbz Qaq.
Import alignment.
Lemma returned_set_table_aligned {F}(s t:state 64 F) tab ret:
mapped s ->has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->aligned 3 tab.
Proof.
intros M T Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & _).
change(eval s (panLang.Load One (increment(strlit "t")(n2w 0)))=Some v)in Read;cbn[eval]in Read.
rewrite(increment_eval s _ _ _ T)in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read.
destruct(classical_dec _)as[D|D];[|discriminate Read].
apply mapped_word_aligned;rewrite <-(proj2 M);rewrite(proj1 WORD_ADD_0)in D;exact D.
Qed.
Theorem fresh_deletion_union_set {F}(s t:state 64 F)parent tab key value ret P:
mapped s ->frame_record parent ->fresh_scratch_deletion s tab parent ->has_word s(strlit "t")tab ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->
exists W,disjoint_cells P W /\writes_within W (memory s)(memory t).
Proof.
intros M Fr (keys & nodes & ord & Layout & Cells) T K V Run Band.
assert(Ftab:frame_record tab).
{ pose proof(returned_set_table_aligned s t tab ret M T Run)as Al;destruct Fr as(_ & Roof & _);destruct Layout as(Lo & A & B & C & End);split;[lia|split;[lia|exact Al]]. }
assert(Slots:forall i w,i<88 ->i mod 8=0 ->List.In(i,w)(deletion_header_words keys nodes ord) ->leaf_table_slot s tab i w).
{ intros i w Small Div In;exact(conj(scalar_frame_access s tab i M Ftab ltac:(lia) Div)(Cells i w In)). }
apply(scratch_first_union_frame s t tab keys nodes ord parent (n2w 1)(n2w 0)key value ret 4 M T K V Layout);try exact Run;try exact Band;try reflexivity.
{ apply Cells;cbn;auto 12. }
{ intros off w [Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;apply Slots;try reflexivity;cbn;auto 12. }
all:try solve[change(1<=4);lia|change(0<4);lia].
all:apply Slots;try reflexivity;cbn;auto 12.
Qed.
End QVu.

Module QcQI.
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
Import QbCD QSg QrN Qac.
Import Parameters.
Import Q5j QsK QbHL QbzL QIq QVu Qbec Qbz.
Lemma scratch_singleton_root {F}(s:state 64 F)tab keys nodes ord parent:
mapped s ->frame_record parent ->scratch_table_order tab keys nodes ord parent 24 4 ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->leaf_table_slot s tab 56(n2w 1).
Proof.
intros M Fr Region (( _ & _ & _ & _ & _ & _ & Len & _) & _ & Root & _).
split;[|exact Root].
assert(Ftab:frame_record tab).
{ destruct Fr as(_ & Roof & _);destruct Region as(Lo & A & B & C & End);split;[lia|split;[lia|]].
apply mapped_word_aligned;rewrite <-(proj2 M);pose proof(proj1 Len)as Al;rewrite(proj1 WORD_ADD_0)in Al;exact Al. }
exact(scalar_frame_access s tab 56 M Ftab ltac:(lia) eq_refl).
Qed.
Theorem scratch_split_setup {F}(s t:state 64 F)tab keys nodes ord parent d value ret:
scratch_table_order tab keys nodes ord parent 24 4 ->frame_record parent ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->
w2n d<160 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros Region Fr State Strict M T D V Run a Out.
pose proof State as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _ & _ & Tag & _).
pose proof(scratch_singleton_root s tab keys nodes ord parent M Fr Region State)as Root.
destruct(terminal_setup_call s t insertion_allocations nodes (n2w 1)(n2w 160)d ret Tag D ltac:(change(w2n d<=160);lia)
(header_read_at _ _ _ _ T (proj1 Ns)(proj2 Ns))(header_read_at _ _ _ _ T (proj1 Root)(proj2 Root)) Run)
as (u & fin & N & P & Frame & Keep & Tail & End).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Frame;exact M).
assert(Su:apart_singleton u tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(apart_singleton(state_frame u)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite Frame;exact State).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite <-End,<-Frame.
apply(scratch_allocation_pair_frame u fin tab keys nodes ord parent d value ret Region Su Mu);try assumption.
all:unfold has_word;match goal with |- FLOOKUP _ ?k=_=>rewrite(Keep k eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));assumption end.
Qed.
End QcQI.

Module QdhI.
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
Import QbCD QSg QrN Qac.
Import Q4Y QbyP QbVI QFn QB4.
Import QcQI QbHL QsK QbzL QIq Q1t.
Theorem scratch_singleton_comparison {F}(s t:state 64 F)tab keys nodes ord parent a b value ret:
scratch_table_order tab keys nodes ord parent 24 4 ->frame_record parent ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w 20) ->has_word s(strlit "leaf")(n2w 1) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
forall x,outside_deletion parent x ->memory t x=memory s x.
Proof.
intros Region Fr State M T B A Len Leaf V Run x Out.
destruct(compared_access_path s t a b 20 ret M B A Len (or_introl eq_refl) Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Small & New & Frame)].
all:change(memory(state_frame t)x=memory s x);rewrite Frame.
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof State as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
apply(proj2(update_existing_footprint pre fin nodes(n2w 1)value ret (header_read_at _ _ _ _ Tp (proj1 Ns)(proj2 Ns))
ltac:(apply bind_other;[discriminate|exact Leaf]) ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up)).
intro Eq;apply(scratch_write_excluded _ _ _ _ _ (n2w 1)(n2w 1)x Region ltac:(change(1<=4);lia) ltac:(change(1<=4);lia) Out);right;left;exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
apply(scratch_split_setup pre fin tab keys nodes ord parent d value ret Region Fr State Small M);try exact New;try exact Out.
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End QdhI.

Module Q5k.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.

Import QIS QFn QfT.
Import Qh9 QhP.
Import Qpd QB4.
Import QcQI QbHL QsK QbzL QIq QdhI.
Theorem scratch_second_set {F}(s t:state 64 F)tab keys nodes ord parent key value ret:
scratch_table_order tab keys nodes ord parent 24 4 ->frame_record parent ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros Region Fr State M T K V Run a Out.
pose proof(scratch_singleton_root s tab keys nodes ord parent M Fr Region State)as Root.
pose proof State as(( _ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _) & _ & _ & Tag & _).
assert(Tree:ordered_nodes s nodes(n2w 160)(fun i=>i=n2w 1)(fun _=>n2w 160)).
{ intros i ->;split;[exact Tag|split;[reflexivity|contradiction]]. }
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w 20))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w 20))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Oe:ordered_nodes entry nodes(n2w 20*n2w 8)%w (fun i=>i=n2w 1)(fun _=>n2w(20*8))) by(rewrite word_mul_n2w;exact Tree).
destruct(lookup_terminal_result entry z tab (n2w 20) nodes(n2w 1) _ _ val eq_refl Len Ns Root Oe eq_refl Call) as (leaf & -> & Valid & Terminal).
change(leaf=n2w 1) in Valid;subst leaf.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")(n2w 1)) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in End;cbn [evaluate_body zero_leaf_guard eval] in End;rewrite L in End.
change(evaluate(set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+n2w 1*n2w 24)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(n2w 1*n2w 24+n2w 0))%w)=Some(ValWord(keys+n2w 1*n2w 24)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(S0:apart_singleton st0 tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(apart_singleton(state_frame st0)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite F0;exact State).
change(memory last a=memory(state_frame s)a);rewrite <-F0.
apply(scratch_singleton_comparison st0 last tab keys nodes ord parent (keys+n2w 1*n2w 24)%w key value ret Region Fr S0 (mapped_preserved _ entry _ _ Call M)).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- exact Adr.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact L.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- exact End.
- exact Out.
Qed.
End Q5k.

Module Q2s.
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
Import Qa1 QSE QcE Qgw QQ Qhv QaF QaN QT QU Qtv Qw3 QaB QN QSD QaI Qfz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qgz QfT Qkw QNA QdA Qba QVP QDM QbA Qm4 QdD Qje.
Import QaBk Qcu.

Import QbLa.
Import Qa1 QSE QcE Qgw QQ Qhv QaF QaN QT QU Qtv Qw3 QaB QN QSD QaI Qfz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qgz QfT Qkw QNA QdA Qba QVP QDM QbA Qm4 QdD Qje.
Import QaBk Qcu.

Import QIS QGG Qfv QSg Qcg Qau QaU QaD QrN Qac.

 
Definition linked_nodes {F} (s:state 64 F) nodes bits (live:word 64->Prop) (tag:word 64->word 64) :=
forall i, live i -> valid_field s nodes i 24 (tag i) /\ w2n(tag i)<=w2n bits /\
(tag i<>bits -> exists l h,valid_field s nodes i 8 l /\ valid_field s nodes i 16 h /\ live l /\ live h).



Lemma leaf_walk_linked {F} (s t:state 64 F) nodes bits live tag i :
linked_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "keybits") bits -> has_word s (strlit "n") i -> live i ->
evaluate(leaf_loop,s)=(None,t) -> exists leaf,has_word t (strlit "n") leaf /\ live leaf /\ (leaf=n2w 0 \/ tag leaf=bits).
Proof.
remember(clock s) as fuel;revert s i Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Run.
change leaf_loop with (While (cursor_guard(strlit "n")) leaf_body) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run.
destruct (bool_decide(i=n2w 0)) eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as <-;exists (n2w 0);auto. }
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> exists child,live child /\ has_word u (strlit "n") child /\
linked_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "keybits") bits).
{ intro Rep;destruct(O _ Live) as (Tag & _ & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) i i res B I K Tag ltac:(contradiction) E Rep) as (Diff & _);contradiction.
- destruct(Edges Ne) as (l & h & L & H & VL & VH).
destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) l h res B I K Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:lazymatch goal with |-context[set_var _ (ValWord ?child) _]=>exists child end;
split;[assumption|split;[apply bind_same|split;[exact O|split;apply bind_other;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl) as (child & Valid & J & O' & B' & K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as <-;exists i;split;[unfold has_word;rewrite(leaf_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|split;[exact Live|right;exact(break_at_leaf_tag (dec_clock s) u nodes i bits (tag i) B I K (proj1(O _ Live)) E)]].
Qed.
Theorem lookup_linked_result {F} (s t:state 64 F) tab bytes nodes root live tag ret :
has_word s (strlit "t") tab -> leaf_table_slot s tab 0 bytes -> leaf_table_slot s tab 40 nodes ->
leaf_table_slot s tab 56 root -> linked_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i /\ (i=n2w 0 \/ tag i=(bytes*n2w 8)%w).
Proof.
intros T [D0 H0] [D40 H40] [D56 H56] O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (bits & last & Read & Body & ->).
change(eval s read_key_bits=Some bits) in Read;unfold read_key_bits in Read;cbn [eval extra.OPT_MMAP] in Read;
rewrite (header_read_at s tab 0 bytes T D0 H0) in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits) in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w) s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (ptr & mid & Read & Tail & ->).
change(eval one (table_arg 40)=Some ptr) in Read;rewrite (header_read_at one tab 40 nodes ltac:(apply bind_other;[discriminate|exact T]) D40 H40) in Read;injection Read as <-.
set(two:=set_var(strlit "nodes")(ValWord nodes) one) in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (i & fin & Read & Run & ->).
change(eval two (table_arg 56)=Some i) in Read;rewrite (header_read_at two tab 56 root ltac:(repeat(apply bind_other;[discriminate|]);exact T) D56 H56) in Read;injection Read as <-.
set(entry:=set_var(strlit "n")(ValWord root) two) in *.
destruct(seq_return_after leaf_loop (panLang.Return(Var Local(strlit "n"))) entry fin ret
ltac:(intros a b w R;exact(proj2(walk_preserves_sound (strlit "t") leaf_loop eq_refl a b _ R))) Run) as (u & Loop & End).
destruct(leaf_walk_linked entry u nodes (bytes*n2w 8)%w live tag root O
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Live Loop) as (leaf & L & Valid & Terminal).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
Theorem insertion_walk_linked {F} (s t:state 64 F) nodes bits live tag d :
linked_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "d") d -> w2n d<=w2n bits -> walk_positions s live ->
evaluate(insert_loop,s)=(None,t) -> walk_positions t live.
Proof.
remember(clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> O B D Cut (i & p & I & Live & P & Parent) Run;rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s (cursor_guard (strlit "n"))) as [[[w]| | ]|] in Run;try discriminate Run.
destruct(negb _) in Run;[|injection Run as <-;exists i,p;auto].
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(insert_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> walk_positions u live /\ linked_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "d") d).
{ intro Rep;destruct(O _ Live) as (Tag & Width & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- exfalso;destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) i i res B I D Tag ltac:(rewrite Eq;lia) E Rep) as (Lt & _);rewrite Eq in Lt;lia.
- destruct(Edges Ne) as (l & h & L & H & VL & VH).
destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) l h res B I D Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:split;[lazymatch goal with |-walk_positions (set_var _ (ValWord ?child) _) _ =>exists child,i end;
split;[apply bind_same|split;[assumption|split;[apply bind_other;[discriminate|apply bind_same]|auto]]]|].
all:split;[exact O|split];repeat (apply bind_other;[discriminate|]);assumption. }
assert (Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try (destruct(Repeat eq_refl) as (Positions & Ou & Bu & Du);exact(IH _ Step u eq_refl Ou Bu Du Cut Positions Run)).
injection Run as <-;exists i,p;split;[|split;[exact Live|split;[|exact Parent]]].
- unfold has_word;rewrite (insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I.
- unfold has_word;rewrite (insert_break_binding _ _ (strlit "p") ltac:(discriminate) E);exact P.
Qed.
Theorem insertion_setup_linked {F} (s t:state 64 F) tail nodes root bits live tag d ret :
linked_nodes s nodes bits live tag -> live root -> has_word s (strlit "d") d -> w2n d<=w2n bits ->
eval s (table_slot 40)=Some(ValWord nodes) -> eval s (table_slot 56)=Some(ValWord root) ->
evaluate(insertion_setup tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,walk_positions u live /\ state_frame u=state_frame s /\
(forall key,walk_preserves key insert_loop=true -> key<>strlit "nodes" -> key<>strlit "n" -> key<>strlit "p" ->
FLOOKUP(locals u) key=FLOOKUP(locals s) key) /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ state_frame fin=state_frame t.
Proof.
intros O Live D Cut Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_slot 40)=Some v) in Read;rewrite Nodes in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (zero & next & [= <-] & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More) as (i & fin & Read & E & ->).
assert (Eq:eval (set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)) (table_slot 56)=eval s (table_slot 56)) by
(unfold table_slot;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set (entry:=walk_entry s nodes root) in *.
destruct(seq_return_after _ _ _ _ _ (@insert_walk_no_return F) E) as (u & Loop & Tail).
assert (Pos:walk_positions entry live).
{ exists root,(n2w 0);split;[apply bind_same|split;[exact Live|split;[apply bind_other;[discriminate|apply bind_same]|auto]]]. }
exists u,fin;split.
- exact(insertion_walk_linked entry u nodes bits live tag d O ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
ltac:(repeat(apply bind_other;[discriminate|]);exact D) Cut Pos Loop).
- pose proof(proj1(walk_preserves_sound (strlit "t") insert_loop eq_refl entry u _ Loop) I) as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros key Safe Ns N P;pose proof(proj1(walk_preserves_sound key insert_loop Safe entry u _ Loop) I) as Keep.
pose proof (f_equal snd Keep) as K;change (FLOOKUP(locals u) key=FLOOKUP(locals entry) key) in K.
rewrite K;unfold entry,walk_entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Q2s.

Module Q5J.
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
Import QU QaF QaN Qq8 QgE QQ QdD Qm4 Qfv QY.


Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import Qpd.
Import QsT QagO Qi8.
Import Qsy Qdt Qbp QTK QIq Qcz.
Import QUr QTt Qai8 Qam QaG Qat.
Import Parameters.
Import QsK QSO QUF QbcB QbzL.
Import Qs6 QcbD QbHL Q5j Q3W QcV QGG QrN QfT Qac Q4Y Q1t QFn QB4 QIS QkN QpI Qdt Q5k Q2s.
Open Scope N_scope.
Local Opaque evaluate guest_table.

 
Lemma relink_apart {F}(s t:state 64 F)(tab keys nodes ord ni nl n p a:word 64) stride cap ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros(R & _ & Rn & _)(S & _ & Sn & _) BI BL BN BP T Ns I Lf N P Run.
destruct(insertion_relink_values s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w & _ & In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off [0;8;16;24] ->a<>node_field_word nodes i(n2w off)).
{ intros i off B O;apply(node_cell_apart a nodes i cap off B ltac:(cbn in O;lia) Rn Sn). }
assert(Header:a<>(tab+n2w 56)%w)by exact(header_word_apart a tab 56 ltac:(lia) R S).
unfold relink_word_pairs in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try (symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=node_field_word nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption) ltac:(cbn;auto 6) Eq)end].
Qed.
Lemma internal_split_apart {F}(s t:state 64 F)(tab keys nodes ord ni nl n p bit a cw:word 64) stride cap ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->distinct_leaf_arrays tab nodes ord cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n ni<=w2n cw ->
unused_node_header s tab ni cw ->leaf_table_slot s tab 40 nodes ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Dist BI BL BN BP Bw Head Ns Code T Bit L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(unused_internal_words entry z tab nodes ni cw bit id Code eq_refl eq_refl Head Bw Ns Call)as(-> & Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Keep:forall c,c<>(tab+n2w 64)%w ->~internal_cells nodes ni c ->memory z c=memory s c).
{ intros c D Out;rewrite Words,initialized_word_elsewhere by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply offset_equal in Eq;[discriminate|reflexivity|reflexivity].
- intros(off & In & Eq);apply(proj1(distinct_leaf_addresses _ _ _ _ ni ni Dist BI BI)40(n2w off)ltac:(lia));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(relink_apart pre fin tab keys nodes ord ni nl n p a stride cap ret Room Ap BI BL BN BP Tp Read (bind_same _ _ _));try exact Tail;try (apply bind_other;[discriminate|assumption]).
- change(memory z a=memory s a);destruct Room as(R & _ & Rn & _);destruct Ap as(S & _ & Sn & _).
apply Keep;[exact(header_word_apart a tab 64 ltac:(lia) R S)|exact(internal_cells_apart a nodes ni cap BI Rn Sn)].
Qed.

 
Lemma allocation_pair_apart {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit a:word 64) size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->cap<dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Bn Bp Small M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:w2n next<=cap)by lia.
destruct(in_capacity_apart_leaf_layout entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_ & _ & -> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Alloc:unused_node_header pre tab(next+n2w 1)%w(n2w cap))by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Layout as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(internal_split_apart pre fin tab keys nodes ord(next+n2w 1)%w next n p bit a(n2w cap)stride cap ret Room Ap Dist);
try (rewrite Ni;lia);try lia;try exact Alloc;try exact Ns;try exact Tail;try apply bind_same;try (apply bind_other;[discriminate|assumption]).
+ rewrite Ni,w2n_n2w,N.mod_small by exact Small;lia.
+ exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- exact(new_leaf_apart entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call Room Ap).
Qed.

 
Lemma insert_path_apart_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->
linked_nodes s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->
eval s(table_slot 40)=Some(ValWord nodes) ->eval s(table_slot 56)=Some(ValWord root) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Small O Live B Cut Nodes Root M T D V Run.
destruct(insertion_setup_linked s t insertion_allocations nodes root bits live tag d ret O Live D Cut Nodes Root Run)
as(u & fin & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Layu:apart_insertion_layout u tab keys nodes ord pos size stride cap)
by(change(apart_insertion_layout(state_frame u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:node_header u tab(n2w 0)next cap stride)
by(change(node_header(state_frame u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
refine(allocation_pair_apart u fin tab keys nodes ord pos next i p d a size stride cap value ret Room Ap Layu Headu Nx Ps(B i Li) Bp Small Mu _ _ _ I P Tail).
- unfold has_word;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold has_word;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.



 





 





Lemma comparison_cases_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
cap<dimword 64 ->size*8<dimword 64 ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord ka) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->has_word s(strlit "leaf")leaf ->w2n leaf<=cap ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a \/(~(w2n next+1<=cap /\w2n pos<cap) /\exists f g d fin,w2n d<size*8 /\evaluate(insertion_setup insertion_allocations,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin).
Proof.
intros Room Ap Lay Head Small Bsz O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(compared_access_path s t ka b size ret M K A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Dsm & New & Frame)];
[left;change(memory(state_frame t)a=memory s a);rewrite Frame;change(memory fin a=memory s a)|].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(update_existing_footprint pre fin nodes leaf value ret(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
ltac:(apply bind_other;[discriminate|exact L]) ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up)as(_ & Keep).
destruct Room as(_ & _ & Rn & _);destruct Ap as(_ & _ & Sn & _).
exact(Keep a(node_cell_apart a nodes leaf cap 8 Bl ltac:(lia) Rn Sn)).
- destruct(classic(w2n next+1<=cap /\w2n pos<cap))as[(Nx & Ps)|No];[left|right;split;[exact No|exists f,g,d,fin;split;[exact Dsm|split;[exact New|exact Frame]]]].
change(memory(state_frame t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:state_frame pre=state_frame s)by reflexivity.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':apart_insertion_layout pre tab keys nodes ord pos size stride cap)by(change(apart_insertion_layout(state_frame pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':node_header pre tab(n2w 0)next cap stride)by(change(node_header(state_frame pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':linked_nodes pre nodes(n2w size*n2w 8)%w live tag)by(change(linked_nodes(state_frame pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(insert_path_apart_linked pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d a live tag size stride cap value ret
Room Ap Lay' Head' Nx Ps Small O' Live B ltac:(rewrite Bits;lia)(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) Mp Tp _ _ New).
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.



Theorem populated_set_cases_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root b a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->
leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a \/~(w2n next+1<=cap /\w2n pos<cap).
Proof.
intros Room Ap Lay Head Small Bsz Width O Live B NZ Rs M T K V Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_linked_result entry z tab (n2w size) nodes root live tag val eq_refl Len Ns Rs O Live Call) as (leaf & -> & Valid & _).
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(Lf:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in End;cbn [evaluate_body zero_leaf_guard eval] in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
assert(Same:memory st0 a=memory s a)by(change(memory(state_frame st0)a=memory(state_frame s)a);rewrite F0;reflexivity).
change(memory last a=memory s a \/~(w2n next+1<=cap /\w2n pos<cap));rewrite<-Same.
assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(state_frame st0));rewrite F0;exact M).
refine(match comparison_cases_linked st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w a live tag size stride cap value ret Room Ap
ltac:(change(apart_insertion_layout(state_frame st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)
Small Bsz ltac:(change(linked_nodes(state_frame st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O) Live B
ltac:(change(leaf_table_slot(state_frame st0)tab 40 nodes);rewrite F0;exact Ns)
ltac:(change(leaf_table_slot(state_frame st0)tab 56 root);rewrite F0;exact Rs) Mst _ _ Adr _ Width Lf(B leaf Valid) _ End with
|or_introl Kept=>or_introl Kept|or_intror(conj No _)=>or_intror No end).
- unfold st0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Q5J.

Module QUs.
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
Import Qad QfS Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw QaZ Qaq QcS Qhl Qa9.
Import Q5J QcbD QbHL QpD QqY Q3W Q5j QIq QGG QrN QfT Qac Q4Y Q1t QFn QB4 QIS QkN QpI Qdt Q5k Q2s.
Import QF3 Q4G Qsy QjT Q5S QaD Qjp Q5c QcV Qba Qa8 QZ.

Import Q3S Qi6 Qs6 Qfo Qa9 QaC Qa1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

 
Definition growth_entry_any {F}(s:state 64 F) tab heap cap stride:=
code s=guest_table /\has_word s(strlit "t")tab /\growth_locals s cap stride /\
has_word s(strlit "ncap")(n2w(2*cap)) /\heap_ptr_at s heap /\w2n heap<=w2n heap_limit.
Lemma grow_stage_keep {F} key off width q cap stride d(s t:state 64 F)(tab heap:word 64) ret:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->(forall s:state 64 F,growth_locals s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->w2n tab+88<=dimword 64 ->
growth_entry_any s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(w fin:state 64 F),growth_entry_any w tab next cap stride /\
(forall a,w2n heap_limit<=w2n a ->a<>(tab+n2w off)%w ->memory w a=memory s a) /\
memory w(tab+n2w off)%w=panSem.Word heap /\w2n heap+(2*cap+1)*d<=w2n next /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small Rt(Code & T & Loc & N & Hp & Limit) E.
destruct(heap_bind_range key _ _ s t heap _ ret Code Hp Limit(growth_amount_named _ _ _ _ _ N(Width _ Loc)) E)
as(u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert(U:has_word u(strlit "t")tab /\growth_locals u cap stride /\has_word u(strlit "ncap")(n2w(2*cap)) /\has_word u key heap).
{ destruct Loc as(Old & Str);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu & Locu & Nu & Dest).
destruct(seq_return_after _ _ _ _ _(frame_statement_exit(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key)(table_arg off)_ heap((cap+1)*d)Cu Dest(grow_amount_eval _ _ _ _(proj1 Locu)(Width _ Locu))Small Room Copy)as(Lv & Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ copy_globals_env(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:has_word v(strlit "t")tab)by(unfold has_word;rewrite Lv;exact Tu).
assert(Dv:has_word v key heap)by(unfold has_word;rewrite Lv;exact Dest).
destruct(return_after_store _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(stored_word _ _ _(Var Local key)_ _(increment_eval v _ _(n2w off)Tv)Dv Put)as(_ & Slot & Other).
destruct(store_keeps_bindings _ _ _ _ Put)as(Lw & Gw).
assert(Tw:has_word w(strlit "t")tab)by(unfold has_word;rewrite Lw;exact Tv).
assert(Locw:growth_locals w cap stride)by(unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu).
assert(Nw:has_word w(strlit "ncap")(n2w(2*cap)))by(unfold has_word;rewrite Lw,Lv;exact Nu).
assert(Hw:heap_ptr_at w next)by(unfold heap_ptr_at;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[exact(conj Cw(conj Tw(conj Locw(conj Nw(conj Hw Lim)))))|split;[|split;[exact Slot|split;[exact Space|split;[exact End|exact Result]]]]].
intros a High Apart;rewrite Other,Outside,Mu;[reflexivity|right;lia|exact Apart].
Qed.

Definition grow_keep_spec {F} cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,w2n tab+88<=dimword 64 ->
growth_entry_any s tab heap cap stride ->evaluate(q,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->(forall off,growth_header_offset off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Lemma grow_stage_spec {F} key off width q cap stride d:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->growth_header_offset off ->(forall s:state 64 F,growth_locals s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->
@grow_keep_spec F cap stride q ->@grow_keep_spec F cap stride(grow_stage key off width q).
Proof.
intros Kt Ks Kn Kc Off Ho Width Large Small Rest s t tab heap ret Rt Entry E a High Apart.
destruct(grow_stage_keep key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small Rt Entry E)
as(next & w & fin & Ew & Keep & _ & _ & End & Result).
rewrite<-Result,(Rest w fin tab next ret Rt Ew End a High Apart);exact(Keep a High(Apart off Ho)).
Qed.
Lemma grow_finish_keep {F}(s t:state 64 F) tab heap cap stride ret:growth_entry_any s tab heap cap stride ->
evaluate(grow_finish,s)=(Some(panSem.Return ret),t) ->forall a,a<>(tab+n2w 16)%w ->a<>(tab+n2w 80)%w ->memory t a=memory s a.
Proof.
intros(_ & T & _ & N & _) E a A16 A80.
destruct (return_after_store _ _ _ _ _ _ E) as (u & First & Tail).
destruct (stored_value _ _ _ _ First) as (v & V).
assert (Word:exists w,v=ValWord w).
{ cbn [eval extra.OPT_MMAP] in V;destruct (eval s (table_arg 16)) as [[[w]| | ]|];try discriminate V;injection V as <-;eauto. }
destruct Word as (w & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) T) V First) as (_ & _ & Other1).
destruct (store_keeps_bindings _ _ _ _ First) as (Lu & _).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Nu:has_word u (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lu;exact N).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & Put & Ret).
destruct (stored_word _ _ _ (Var Local (strlit "ncap")) _ _ (increment_eval _ _ _ (n2w 80) Tu) Nu Put) as (_ & _ & Other2).
rewrite (return_zero_state _ _ _ Ret);cbn [memory empty_locals set_locals].
rewrite Other2,Other1;[reflexivity|exact A16|exact A80].
Qed.
Lemma grow_finish_cap {F}(s t:state 64 F) tab heap cap stride ret:growth_entry_any s tab heap cap stride ->
evaluate(grow_finish,s)=(Some(panSem.Return ret),t) ->memory t(tab+n2w 80)%w=panSem.Word(n2w(2*cap)).
Proof.
intros(_ & T & _ & N & _) E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & First & Tail).
destruct (stored_value _ _ _ _ First) as (v & V).
assert (Word:exists w,v=ValWord w).
{ cbn [eval extra.OPT_MMAP] in V;destruct (eval s (table_arg 16)) as [[[w]| | ]|];try discriminate V;injection V as <-;eauto. }
destruct Word as (w & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) T) V First) as (_ & _ & Other1).
destruct (store_keeps_bindings _ _ _ _ First) as (Lu & _).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Nu:has_word u (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lu;exact N).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & Put & Ret).
destruct (stored_word _ _ _ (Var Local (strlit "ncap")) _ _ (increment_eval _ _ _ (n2w 80) Tu) Nu Put) as (_ & Stored & _).
rewrite (return_zero_state _ _ _ Ret);cbn [memory empty_locals set_locals].
exact Stored.
Qed.
Lemma grow_finish_spec {F} cap stride:@grow_keep_spec F cap stride grow_finish.
Proof.
intros s t tab heap ret Rt Entry E a _ Apart.
apply(grow_finish_keep s t tab heap cap stride ret Entry E a);apply Apart;unfold growth_header_offset;lia.
Qed.

 
Theorem grow_keeps_above_heap_fields {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->(forall off,growth_header_offset off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Proof.
intros Code T Hp Lim Rt D C Ds S Fits Large E.
assert (Post:@grow_keep_spec F cap stride grow_arrays).
{ unfold grow_arrays;apply (grow_stage_spec _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply (grow_stage_spec _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply (grow_stage_spec _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply grow_finish_spec. }
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
intros a High Apart.
lazymatch type of End with evaluate(_,?st)=_=>refine(Post st last tab heap ret Rt _ End a High Apart) end.
unfold growth_entry_any,growth_locals,has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto.
Qed.




 
Lemma grow_call_above {F}(s t:state 64 F) tab heap cap stride idx:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->
leaf_table_slot s tab 80(n2w cap) ->leaf_table_slot s tab 8(n2w stride) ->leaf_table_slot s tab 64 idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
leaf_table_slot t tab 64 idx /\(forall cell,w2n heap_limit<=w2n cell ->
(forall off,growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt (Dc & Cap) (Ds & Str) (Dn & Idx) Fit Large E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
pose proof(grow_keeps_above_heap_fields en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc Cap Ds Str Fit Large Body) as Keep.
split;[split|exact Keep].
- change(memaddrs mid (tab+n2w 64)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dn.
- change(memory mid(tab+n2w 64)%w=panSem.Word idx);rewrite Keep;[exact Idx|rewrite frame_slot_offset by lia;lia|].
intros off O Eq;apply offset_equal in Eq;unfold growth_header_offset in O;try lia;change(dimword 64) with 18446744073709551616;lia.
Qed.
Theorem node_allocation_above {F}(s t:state 64 F) tab heap cap stride next ret:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->
(forall off,(growth_header_offset off \/ off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Lim Hi Rt Small Fit Large Run cell Above Apart.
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
destruct(grow_call_above two u tab heap cap stride next Code T2 Hp Lim Hi Rt (conj Dc C) (conj Ds S) (conj Dn Nv) Fit Large Guard) as(Slot & Frame).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
exact(eq_trans(finish_node_footprint u finish tab next ret Tu Slot End cell Dist)(Frame cell Above (fun off H=>Apart off (or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u)) in Guard;rewrite evaluate_eqn in Guard;injection Guard as <-.
exact(finish_node_footprint two finish tab next ret T2 (conj Dn Nv) End cell Dist).
Qed.

 
Theorem grow_nodes_slot {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
exists ns,memory t(tab+n2w 40)%w=panSem.Word ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit.
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st) in End end.
assert(E0:growth_entry_any e0 tab heap cap stride).
{ unfold growth_entry_any,growth_locals,has_word,e0,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold grow_arrays in End.
destruct(grow_stage_keep(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl)) Rt E0 End)as(n1 & w1 & f1 & E1 & _ & _ & S1 & End1 & R1).
destruct(grow_stage_keep(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl))) Rt E1 End1)as(n2 & w2 & f2 & E2 & _ & Slot & S2 & End2 & R2).
exists n1;split;[|split;[lia|]].
- change(memory last(tab+n2w 40)%w=panSem.Word n1);rewrite<-R1,<-R2.
assert(Hi40:w2n heap_limit<=w2n(tab+n2w 40)%w)by(rewrite frame_slot_offset by lia;lia).
assert(Off:forall off,growth_header_offset off ->off<>40 ->(tab+n2w 40)%w<>(tab+n2w off)%w).
{ intros off O Ne Eq;apply offset_equal in Eq;[lia|reflexivity|unfold growth_header_offset in O;change(dimword 64) with 18446744073709551616;lia]. }
destruct(grow_stage_keep(strlit "order")48(Const(n2w 8))grow_finish cap stride 8 w2 f2 tab n2 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl))) Rt E2 End2)as(n3 & w3 & f3 & E3 & K3 & _ & _ & End3 & R3).
rewrite<-R3,(grow_finish_keep w3 f3 tab n3 cap stride ret E3 End3);[rewrite K3;[exact Slot|exact Hi40|apply Off;unfold growth_header_offset;lia]|apply Off;unfold growth_header_offset;lia|apply Off;unfold growth_header_offset;lia].
- destruct E2 as(_ & _ & _ & _ & _ & L2);lia.
Qed.

 
Theorem grow_header_above {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 80=panSem.Word(n2w(2*cap)) /\
(forall off,(off=0 \/off=8 \/off=24 \/off=56 \/off=64 \/off=72) ->gas_cell t tab off=gas_cell s tab off).
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
split.
2:{ intros off O;unfold gas_cell;apply(grow_keeps_above_heap_fields s t tab heap cap stride ret Code T Hp Lim Rt D C Ds S Fits Large E).
- rewrite frame_slot_offset by lia;lia.
- intros o G Eq;apply offset_equal in Eq;unfold growth_header_offset in G;[lia|change(dimword 64) with 18446744073709551616;lia|change(dimword 64) with 18446744073709551616;lia]. }
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st) in End end.
assert(E0:growth_entry_any e0 tab heap cap stride).
{ unfold growth_entry_any,growth_locals,has_word,e0,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold grow_arrays in End.
destruct(grow_stage_keep(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl)) Rt E0 End)as(n1 & w1 & f1 & E1 & _ & _ & _ & End1 & R1).
destruct(grow_stage_keep(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl))) Rt E1 End1)as(n2 & w2 & f2 & E2 & _ & _ & _ & End2 & R2).
destruct(grow_stage_keep(strlit "order")48(Const(n2w 8))grow_finish cap stride 8 w2 f2 tab n2 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl))) Rt E2 End2)as(n3 & w3 & f3 & E3 & _ & _ & _ & End3 & R3).
unfold gas_cell;change(memory last(tab+n2w 80)%w=panSem.Word(n2w(2*cap)));rewrite<-R1,<-R2,<-R3.
exact(grow_finish_cap w3 f3 tab n3 cap stride ret E3 End3).
Qed.

Lemma grow_call_header_above {F}(s t:state 64 F) tab heap cap stride next:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
has_word t(strlit "t")tab /\node_header t tab(n2w 0)next(2*cap)stride /\
(exists ns,leaf_table_slot t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n heap_limit<=w2n cell ->(forall off,growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt Head D40 Fit Large E.
destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
pose proof(proj1(evaluate_invariants _ _ _ _ Body)) as Dom.
destruct(grow_header_above en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(Cap & Keep).
destruct(grow_nodes_slot en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(ns & Ns & Lo & Up).
split;[unfold has_word;exact T|split;[|split;[exists ns;split;[split;[change(memaddrs mid(tab+n2w 40)%w);rewrite Dom;exact D40|exact Ns]|split;[exact Lo|exact Up]]|exact(grow_keeps_above_heap_fields en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc C Ds S Fit Large Body)]]].
- intros off w Case;change(memaddrs mid(tab+n2w off)%w /\gas_cell mid tab off=panSem.Word w);rewrite Dom.
destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
+ rewrite(Keep 72 ltac:(lia));exact(Head 72 _ (or_introl eq_refl)).
+ rewrite(Keep 64 ltac:(lia));exact(Head 64 _ (or_intror(or_introl eq_refl))).
+ exact(conj Dc Cap).
+ rewrite(Keep 8 ltac:(lia));exact(conj Ds S).
Qed.

 
Theorem new_node_grow_above {F}(s t:state 64 F) tab heap cap stride next ret:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_header t tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\
(exists ns,leaf_table_slot t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n heap_limit<=w2n cell ->(forall off,(growth_header_offset off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Head D40 Hp Lim Hi Rt Small Grow Fit Large Run.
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
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert(I:has_word two(strlit "next")next) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard.
change(evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_header_above two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head D40 Fit Large Guard)
as(Tu & Hu & (ns & (Du & Su) & Lo & Up) & Frame).
destruct(finish_unused_header u finish tab next(2*cap)stride ret Tu Hu End)as(Ret & Hf).
pose proof(finish_node_footprint u finish tab next ret Tu(Hu 64 _ (or_intror(or_introl eq_refl))) End) as Fin.
split;[exact Ret|split;[exact Hf|split]].
- exists ns;split;[split|split;[exact Lo|exact Up]].
+ change(memaddrs finish(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Du.
+ change(memory finish(tab+n2w 40)%w=panSem.Word ns);rewrite Fin;[exact Su|].
intro Eq;apply offset_equal in Eq;[discriminate|reflexivity|reflexivity].
- intros cell Above Apart.
change(memory finish cell=memory s cell);rewrite Fin by(apply Apart;right;reflexivity).
exact(Frame cell Above(fun off H=>Apart off(or_introl H))).
Qed.

 
Theorem new_internal_grow_above {F}(s t:state 64 F) tab heap cap stride next bit ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n next ->w2n next<=2*cap ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\(exists ns,leaf_table_slot t tab 40 ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n heap_limit<=w2n cell ->seg_apart cell tab 88 ->memory t cell=memory s cell).
Proof.
intros Code T Bit Head D40 Hp Lim Hi Rt Small Grow Bound Fit Large Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
destruct(new_node_grow_above entry z tab heap cap stride next id Code eq_refl Head D40 Hp Lim Hi Rt Small Grow Fit Large Node)
as(-> & _ & (ns & Ns & _ & Up) & Keep).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Nsp:leaf_table_slot pre tab 40 ns) by exact Ns.
destruct(initialize_internal_effect pre fin tab ns next bit ret Tp (bind_same _ _ _) Bp Nsp Tail) as(Id & _ & Writes).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
assert(Out:forall cell,w2n heap_limit<=w2n cell ->~internal_cells ns next cell).
{ intros cell High;apply(internal_cells_apart cell ns next(2*cap) Bound Rn);right;lia. }
assert(Hi40:w2n heap_limit<=w2n(tab+n2w 40)%w)by(rewrite frame_slot_offset by lia;lia).
split;[exact Id|split].
- exists ns;split;[split|exact Up].
+ change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+ change(memory fin(tab+n2w 40)%w=panSem.Word ns);rewrite Writes,initialized_word_elsewhere by exact(Out _ Hi40);exact(proj2 Ns).
- intros cell High Apart;change(memory fin cell=memory s cell).
rewrite Writes,initialized_word_elsewhere by exact(Out _ High).
change(memory z cell=memory s cell);apply Keep;[exact High|].
intros off O;apply header_word_apart;[unfold growth_header_offset in O;lia|exact Rt|exact Apart].
Qed.

 
Theorem growing_split_above {F}(s t:state 64 F)(tab heap ni nl n p bit a:word 64) cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
node_header s tab(n2w 0)ni cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n ni ->w2n ni<=2*cap ->w2n nl<=2*cap ->w2n n<=2*cap ->w2n p<=2*cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
w2n heap_limit<=w2n a ->seg_apart a tab 88 ->memory t a=memory s a.
Proof.
intros Code T Bit L N P Head D40 Hp Lim Hi Rt Small Grow BI BL BN BP Fit Large Run High Apart.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(new_internal_grow_above entry z tab heap cap stride ni bit id Code eq_refl eq_refl Head D40 Hp Lim Hi Rt Small Grow BI Fit Large Call)
as(-> & (ns & Ns & Up) & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns))by exact(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns)).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
assert(Room:table_room tab ns ns ns 32(2*cap))by(unfold table_room;repeat split;lia).
assert(Ap:table_apart a tab ns ns ns 32(2*cap))by(unfold table_apart,seg_apart;repeat split;[exact Apart|right;lia..]).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(relink_apart pre fin tab ns ns ns ni nl n p a 32(2*cap) ret Room Ap BI BL BN BP Tp Read (bind_same _ _ _));try exact Tail;try (apply bind_other;[discriminate|assumption]).
- exact(Keep a High Apart).
Qed.

 
Theorem crossing_pair_above {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit heap a:word 64) size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->w2n n<=cap ->w2n p<=cap ->2*cap<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Bn Bp Small Hp Lim Hi Fit Large M T Bit V N P Run High.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:w2n next<=cap)by lia.
destruct(in_capacity_apart_leaf_layout entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_ & _ & -> & Gz & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct Room as(Rt & Rk & Rn & Ro);destruct Ap as(St & Sk & Sn & So).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(growing_split_above pre fin tab heap(next+n2w 1)%w next n p bit a cap stride ret);try exact Tail;try exact High;try exact St;try exact Rt;try exact Fit;try exact Large;try exact Hi;try exact Lim;
try (rewrite Ni;lia);try lia;try apply bind_same;try (apply bind_other;[discriminate|assumption]).
+ exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
+ exact Next.
+ exact(proj1 Ns).
+ unfold heap_ptr_at;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp.
- exact(new_leaf_apart entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call(conj Rt(conj Rk(conj Rn Ro)))(conj St(conj Sk(conj Sn So)))).
Qed.

Lemma insert_path_crossing_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->
linked_nodes s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->
eval s(table_slot 40)=Some(ValWord nodes) ->eval s(table_slot 56)=Some(ValWord root) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Hp Lim Hi Fit Large O Live B Cut Nodes Root M T D V Run High.
destruct(insertion_setup_linked s t insertion_allocations nodes root bits live tag d ret O Live D Cut Nodes Root Run)
as(u & fin & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Layu:apart_insertion_layout u tab keys nodes ord pos size stride cap)
by(change(apart_insertion_layout(state_frame u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:node_header u tab(n2w 0)next cap stride)
by(change(node_header(state_frame u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
assert(Hpu:heap_ptr_at u heap)by(unfold heap_ptr_at;change(FLOOKUP(globals(state_frame u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
refine(crossing_pair_above u fin tab keys nodes ord pos next i p d heap a size stride cap value ret Room Ap Layu Headu Nx Ps Pos1(B i Li) Bp Small Hpu Lim Hi Fit Large Mu _ _ _ I P Tail High).
- unfold has_word;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold has_word;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.



Theorem comparison_above_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->w2n heap_limit<=w2n a ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord ka) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->has_word s(strlit "leaf")leaf ->w2n leaf<=cap ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Hp Lim Hi Fit Large High O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(comparison_cases_linked s t tab keys nodes ord pos next root leaf b ka a live tag size stride cap value ret Room Ap Lay Head ltac:(lia) Bsz O Live B Ns Rs M T K A Len Width L Bl V Run)
as[Kept|(No & f & g & d & fin & Dsm & New & Frame)];[exact Kept|].
assert(Eqc:w2n next=cap)by lia.
change(memory(state_frame t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:state_frame pre=state_frame s)by reflexivity.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':apart_insertion_layout pre tab keys nodes ord pos size stride cap)by(change(apart_insertion_layout(state_frame pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':node_header pre tab(n2w 0)next cap stride)by(change(node_header(state_frame pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':linked_nodes pre nodes(n2w size*n2w 8)%w live tag)by(change(linked_nodes(state_frame pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Hpp:heap_ptr_at pre heap)by exact Hp.
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(insert_path_crossing_linked pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d heap a live tag size stride cap value ret
Room Ap Lay' Head' Eqc Ps Pos1 Small Hpp Lim Hi Fit Large O' Live B ltac:(rewrite Bits;lia)(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) Mp Tp _ _ New High).
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.



Theorem populated_set_above_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->w2n heap_limit<=w2n a ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->
leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Width Hp Lim Hi Fit Large High O Live B NZ Rs M T K V Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_linked_result entry z tab (n2w size) nodes root live tag val eq_refl Len Ns Rs O Live Call) as (leaf & -> & Valid & _).
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(Lf:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in End;cbn [evaluate_body zero_leaf_guard eval] in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
assert(Same:memory st0 a=memory s a)by(change(memory(state_frame st0)a=memory(state_frame s)a);rewrite F0;reflexivity).
change(memory last a=memory s a);rewrite<-Same.
assert(Hpst:heap_ptr_at st0 heap)by(unfold heap_ptr_at;change(FLOOKUP(globals(state_frame st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(state_frame st0));rewrite F0;exact M).
refine(comparison_above_linked st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap a live tag size stride cap value ret Room Ap
ltac:(change(apart_insertion_layout(state_frame st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)
Nx Ps Pos1 Small Bsz Hpst Lim Hi Fit Large High ltac:(change(linked_nodes(state_frame st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O) Live B
ltac:(change(leaf_table_slot(state_frame st0)tab 40 nodes);rewrite F0;exact Ns)
ltac:(change(leaf_table_slot(state_frame st0)tab 56 root);rewrite F0;exact Rs) Mst _ _ Adr _ Width Lf(B leaf Valid) _ End).
- unfold st0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End QUs.

Module QNb.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import finite_map.
Import words.
Import lemmas.
Import string.
Import Base Classical.
Import Ast.
Import Qat QaF QaN Qkb QgE QQ QdD Qm4 Qfv QY.
Import Qad QfS Qae QaI QaU QaB Qfo Qkw QaZ Qaq QcS Qhl Qa9.
Import QT QN Qa1 QdA Qba QfT QbVG QbCA Qb1Y QEC Q2s QpD QZ Qa8 QTK QTt QIq Qam Qdt Qsy QcV QbcB Q3e QF3 Qq8 Qrs QaD Q3W QqY Q5j Qs6 Q1t QFn Q4Y QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k QUr Qcg QaC Qaj QU Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.

 
Lemma node_field_unique(nodes i j:word 64) cap x y:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->
node_field_word nodes i(n2w x)=node_field_word nodes j(n2w y) ->i=j /\x=y.
Proof.
intros Room I J X Y E;apply(f_equal w2n) in E.
assert(Small:forall off,off<32 ->w2n(n2w off:word 64)=off) by
(intros off Bound;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(bounded_node_field nodes i (n2w x) cap),(bounded_node_field nodes j (n2w y) cap) in E;
try rewrite Small by assumption;try lia.
rewrite !Small in E by assumption;assert(A:w2n i=w2n j) by lia;split;[rewrite <-(n2w_w2n i),<-(n2w_w2n j),A;reflexivity|lia].
Qed.
Lemma replay_cell path(m:word 64->word_lab 64) c:
replay_links path m c=m c \/exists w,replay_links path m c=panSem.Word w /\List.In(c,w)path.
Proof.
revert m;induction path as[|(dst,w)tl IH];intros m;cbn[replay_links];[left;reflexivity|].
destruct(IH(apply_word dst w m))as[E|(v & E & In)];[|right;exists v;split;[exact E|right;exact In]].
rewrite E;unfold apply_word;destruct(decide(c=dst))as[->|_];[right;exists w;split;[reflexivity|left;reflexivity]|left;reflexivity].
Qed.

Ltac refute_field NoAlias Hdr :=
match goal with
| E:node_field_word ?nodes ?a(n2w ?x)=node_field_word ?nodes ?b(n2w ?y) |- _ =>
exact(NoAlias a b x y ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia)
ltac:(first[right;lia|left;congruence|left;let Q:=fresh in intro Q;rewrite Q in *;contradiction]) E)
| E:(?tab+n2w 56)%w=node_field_word ?nodes ?b(n2w ?y) |- _ =>exact(Hdr b y ltac:(assumption) ltac:(lia) E)
end.

Theorem relink_linked {F}(s t:state 64 F) tab nodes cap ni nl n p d bits live tag ret:
nodes_separate tab nodes cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
ni<>nl ->ni<>n ->nl<>n ->ni<>p ->~live ni ->~live nl ->live n ->(forall i,live i ->w2n i<=cap) ->
d<>bits ->w2n d<=w2n bits ->
linked_nodes s nodes bits live tag ->valid_field s nodes ni 24 d ->valid_field s nodes nl 24 bits ->
memaddrs s(node_field_word nodes ni(n2w 8)) ->memaddrs s(node_field_word nodes ni(n2w 16)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
linked_nodes t nodes bits(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Sep BI BL BN BP D1 D2 D3 D4 Fi Fl Ln Bound Dn Dw O Vi Vl Mi8 Mi16 T R I L S P Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
destruct(relink_result_shape _ _ _ _ _ _ _ _ _ T R I L S P Run) as (lo & hi & dst & Pair & Target & Mem).
pose proof Sep as(Rt & Rn & HS).
assert(NoAlias:forall i j x y,w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->(i<>j \/x<>y) ->
node_field_word nodes i(n2w x)<>node_field_word nodes j(n2w y)).
{ intros i j x y Bi Bj Bx By Diff Eq;destruct(node_field_unique nodes i j cap x y Rn Bi Bj Bx By Eq);tauto. }
assert(Hdr:forall i x,w2n i<=cap ->x<32 ->(tab+n2w 56)%w<>node_field_word nodes i(n2w x)).
{ intros i x B X;apply(header_outside_nodes tab nodes cap i(n2w x)56 Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|lia]. }
assert(Cell:forall c,memory t c=memory s c \/exists w,memory t c=panSem.Word w /\List.In(c,w)
[(node_field_word nodes ni(n2w 0),p);(node_field_word nodes nl(n2w 0),ni);(node_field_word nodes n(n2w 0),ni);
(node_field_word nodes ni(n2w 8),lo);(node_field_word nodes ni(n2w 16),hi);(dst,ni)])
by(intros c;rewrite Mem;apply replay_cell).
assert(LoHi:(lo=nl \/lo=n) /\(hi=nl \/hi=n))by(destruct Pair as[(-> & ->)|(-> & ->)];auto).
assert(Keep24:forall j,w2n j<=cap ->j<>p \/True ->memory t(node_field_word nodes j(n2w 24))=memory s(node_field_word nodes j(n2w 24))).
{ intros j Bj _;destruct(Cell(node_field_word nodes j(n2w 24)))as[E|(w & _ & In)];[exact E|exfalso].
cbn[List.In]in In;repeat destruct In as[E|In];try contradiction;apply(f_equal fst)in E;cbn[fst]in E;
destruct Target as[->|[->| ->]];refute_field NoAlias Hdr. }
assert(Ni8:memory t(node_field_word nodes ni(n2w 8))=panSem.Word lo /\memory t(node_field_word nodes ni(n2w 16))=panSem.Word hi).
{ rewrite Mem;cbn[replay_links];unfold apply_word.
destruct Target as[->|[->| ->]];split;
repeat match goal with |-context[if decide(?a = ?b) then _ else _]=>
first[constr_eq a b;destruct(decide(a=b));[|contradiction]
|let D:=fresh in assert(D:a<>b)by(intro;refute_field NoAlias Hdr||(symmetry in H;refute_field NoAlias Hdr));destruct(decide(a=b));[contradiction|clear D]] end;reflexivity. }
intros i Live;unfold inserted_tag.
destruct(decide(i=ni))as[->|Nni];[|destruct(decide(i=nl))as[->|Nnl]].
- split;[split;[unfold node_link;rewrite Keep24 by auto;exact(proj1 Vi)|rewrite Dom;exact(proj2 Vi)]|split;[exact Dw|intros _]].
exists lo,hi;split;[split;[exact(proj1 Ni8)|rewrite Dom;exact Mi8]|split;[split;[exact(proj2 Ni8)|rewrite Dom;exact Mi16]|]].
unfold inserted_live;destruct LoHi as[[-> | ->][-> | ->]];split;auto.
- split;[split;[unfold node_link;rewrite Keep24 by auto;exact(proj1 Vl)|rewrite Dom;exact(proj2 Vl)]|split;[lia|intros Ne;contradiction]].
- destruct Live as[Lv|[E|E]];[|contradiction|contradiction].
assert(Bi:w2n i<=cap)by exact(Bound i Lv).
destruct(O i Lv)as(Vt & W & Edges).
split;[split;[unfold node_link;rewrite Keep24 by auto;exact(proj1 Vt)|rewrite Dom;exact(proj2 Vt)]|split;[exact W|intros Ne]].
destruct(Edges Ne)as(l & h & Vl8 & Vh16 & Ll & Lh).
assert(Child:forall k c,(k=8 \/k=16) ->node_link s nodes i k c ->
node_link t nodes i k c \/node_link t nodes i k ni).
{ intros k c K Old;unfold node_link in *;destruct(Cell(node_field_word nodes i(n2w k)))as[E|(w & E & In)];[left;rewrite E;exact Old|right;rewrite E].
cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;pose proof(f_equal snd Eq)as Ev;apply(f_equal fst)in Eq;cbn[fst snd]in Eq,Ev;subst w;try reflexivity;exfalso;
destruct K as[->| ->];destruct Target as[->|[->| ->]];try refute_field NoAlias Hdr. }
destruct(Child 8 l(or_introl eq_refl)(proj1 Vl8))as[C8|C8];destruct(Child 16 h(or_intror eq_refl)(proj1 Vh16))as[C16|C16];
[exists l,h|exists l,ni|exists ni,h|exists ni,ni];
(split;[split;[assumption|rewrite Dom;exact(proj2 Vl8)]|split;[split;[assumption|rewrite Dom;exact(proj2 Vh16)]|]]);
unfold inserted_live;auto.
Qed.

Lemma linked_keep {F}(s t:state 64 F) nodes bits live tag:
memaddrs t=memaddrs s ->
(forall j k,live j ->(k=8 \/k=16 \/k=24) ->memory t(node_field_word nodes j(n2w k))=memory s(node_field_word nodes j(n2w k))) ->
linked_nodes s nodes bits live tag ->linked_nodes t nodes bits live tag.
Proof.
intros Dom Keep O i L;destruct(O i L)as((V & M) & W & E).
split;[split;[unfold node_link;rewrite Keep by auto;exact V|rewrite Dom;exact M]|split;[exact W|intros Ne]].
destruct(E Ne)as(l & h & (Vl & Ml) & (Vh & Mh) & Ll & Lh);exists l,h.
split;[split;[unfold node_link;rewrite Keep by auto;exact Vl|rewrite Dom;exact Ml]|split;[split;[unfold node_link;rewrite Keep by auto;exact Vh|rewrite Dom;exact Mh]|auto]].
Qed.

 
Lemma leaf_linked {F}(s t:state 64 F) tab next size stride keys nodes order pos cap value ret bits live tag:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i,live i ->w2n i<=cap /\i<>next) ->linked_nodes s nodes bits live tag ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->linked_nodes t nodes bits live tag.
Proof.
intros M T V Head B P Lay KN Live O Run.
pose proof Lay as(Dist & _ & Pos & Width & _ & Rk & _).
pose proof Dist as(Rt & Rn & Ro & _).
apply(linked_keep s t);[exact(proj1(evaluate_invariants _ _ _ _ Run))| |exact O].
intros j k Lj K;destruct(Live j Lj)as(Bj & Nj).
assert(Kb:k<32)by lia.
assert(Fw:w2n(node_field_word nodes j(n2w k))=w2n nodes+w2n j*32+k).
{ rewrite(bounded_node_field nodes j(n2w k)cap Rn Bj);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]]. }
destruct(distinct_leaf_addresses tab nodes order cap j pos Dist Bj ltac:(lia))as(Hd & _ & Od).
assert(Kw:w2n(n2w k:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]).
apply(apart_unused_leaf s t tab next size stride keys nodes order pos cap value ret M T V Head B P Lay Run).
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
unfold segment_apart in KN;destruct KN as[KN|KN];[right|left];nia.
- intros(off & In & Eq);destruct(node_field_unique nodes j next cap k off Rn Bj B Kb ltac:(cbn in In;lia) Eq)as(Ej & _);exact(Nj Ej).
- exact(Od _ Kw).
- intro Eq;exact(Hd 24 _ ltac:(lia) Kw(eq_sym Eq)).
- intro Eq;exact(Hd 64 _ ltac:(lia) Kw(eq_sym Eq)).
Qed.

 
Lemma internal_linked {F}(s t:state 64 F)(tab nodes next cw bit:word 64) cap ret bits live tag:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next cw ->w2n next<=w2n cw ->leaf_table_slot s tab 40 nodes ->
nodes_separate tab nodes cap ->w2n next<=cap ->(forall i,live i ->w2n i<=cap /\i<>next) ->
memaddrs s(node_field_word nodes next(n2w 24)) ->linked_nodes s nodes bits live tag ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\linked_nodes t nodes bits live tag /\valid_field t nodes next 24 bit.
Proof.
intros C T Bit Head B Ns Sep Bn Live M24 O Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
destruct(unused_internal_words s t tab nodes next cw bit ret C T Bit Head B Ns Run)as(Ret & Words).
pose proof Sep as(Rt & Rn & _).
split;[exact Ret|split].
- apply(linked_keep s t);[exact Dom| |exact O].
intros j k Lj K;destruct(Live j Lj)as(Bj & Nj).
assert(Kb:k<32)by lia.
rewrite Words,initialized_word_elsewhere.
+ destruct(decide _)as[E|_];[exfalso|reflexivity].
apply(header_outside_nodes tab nodes cap j(n2w k)64 Sep Bj);[rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]|lia|symmetry;exact E].
+ intros(off & In & Eq);destruct(node_field_unique nodes j next cap k off Rn Bj Bn Kb ltac:(cbn in In;lia) Eq)as(Ej & _);exact(Nj Ej).
- split;[unfold node_link;rewrite Words;unfold initialized_word,internal_fields|rewrite Dom;exact M24].
destruct(decide(_=node_field_word nodes next(n2w 24)))as[_|Ne];[reflexivity|contradiction].
Qed.

Lemma relink_header {F}(s t:state 64 F) tab nodes cap ni nl n p ret:
nodes_separate tab nodes cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\(forall off,off<88 ->off<>56 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
(memory t(tab+n2w 56)%w=memory s(tab+n2w 56)%w \/memory t(tab+n2w 56)%w=panSem.Word ni).
Proof.
intros Sep BI BL BN BP T R I L S P Run.
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
destruct(relink_result_shape _ _ _ _ _ _ _ _ _ T R I L S P Run) as (lo & hi & dst & Pair & Target & Mem).
assert(Node:forall i x off,w2n i<=cap ->x<32 ->off<88 ->(tab+n2w off)%w<>node_field_word nodes i(n2w x)).
{ intros i x off B X O;apply(header_outside_nodes tab nodes cap i(n2w x)off Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|exact O]. }
pose proof Sep as(Rt & _).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply offset_equal in E;[contradiction|change(dimword 64) with 18446744073709551616;lia..]. }
split.
- intros off O N56;rewrite Mem;match goal with |-replay_links ?path _ _=_ =>destruct(replay_cell path(memory s)(tab+n2w off)%w)as[E|(w & _ & In)];[exact E|exfalso] end.
cbn[List.In]in In;repeat destruct In as[E|In];try contradiction;apply(f_equal fst)in E;cbn[fst]in E;
destruct Target as[->|[->| ->]];
lazymatch type of E with
|node_field_word nodes ?i(n2w ?x)=_ =>exact(Node i x off ltac:(assumption) ltac:(lia) O(eq_sym E))
|(tab+n2w 56)%w=_ =>exact(Off 56 off ltac:(lia) O ltac:(lia) E)
end.
- destruct Target as[->|[->| ->]];[right|left|left];rewrite Mem;cbn[replay_links];unfold apply_word.
+ destruct(decide((tab+n2w 56)%w=(tab+n2w 56)%w));[reflexivity|contradiction].
+ repeat match goal with |-context[if decide(?a = ?b) then _ else _]=>
let D:=fresh in assert(D:a<>b)by(lazymatch b with node_field_word nodes ?i(n2w ?x)=>intro E;exact(Node i x 56 ltac:(assumption) ltac:(lia) ltac:(lia) E) end);destruct(decide(a=b));[contradiction|clear D] end;reflexivity.
+ repeat match goal with |-context[if decide(?a = ?b) then _ else _]=>
let D:=fresh in assert(D:a<>b)by(lazymatch b with node_field_word nodes ?i(n2w ?x)=>intro E;exact(Node i x 56 ltac:(assumption) ltac:(lia) ltac:(lia) E) end);destruct(decide(a=b));[contradiction|clear D] end;reflexivity.
Qed.


Lemma layout_transfer {F}(s t:state 64 F) tab keys nodes ord pos size stride cap:memaddrs t=memaddrs s ->
(forall off,List.In off[0;8;24;32;40;48] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->apart_insertion_layout t tab keys nodes ord pos size stride cap.
Proof.
intros D K(A & B & C & E & G & H & L0 & L8 & L32 & L40 & L24 & L48).
assert(Tr:forall off w,List.In off[0;8;24;32;40;48] ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w In(Dm & V);split;[rewrite D;exact Dm|unfold gas_cell;rewrite K by exact In;exact V]. }
refine(conj A (conj B (conj C (conj E (conj G (conj H (conj (Tr 0 _ _ L0) (conj (Tr 8 _ _ L8) (conj (Tr 32 _ _ L32) (conj (Tr 40 _ _ L40) (conj (Tr 24 _ _ L24) (Tr 48 _ _ L48))))))))))));cbn;auto 7.
Qed.
Lemma header_transfer {F}(s t:state 64 F) tab free next cap stride:memaddrs t=memaddrs s ->
(forall off,List.In off[72;64;80;8] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->
node_header s tab free next cap stride ->node_header t tab free next cap stride.
Proof.
intros D K H off w Cases;destruct(H off w Cases)as(Dm & V);split;[rewrite D;exact Dm|unfold gas_cell;rewrite K;[exact V|]].
destruct Cases as[E|[E|[E|E]]];injection E as -> _;cbn;auto 5.
Qed.

 
Theorem allocation_pair_linked {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit root:word 64) size stride cap value ret live tag:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->
live n ->(p=n2w 0 \/live p) ->w2n bit<w2n(n2w size*n2w 8:word 64) ->leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_nodes t nodes(n2w size*n2w 8)%w(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\
node_header t tab(n2w 0)(next+n2w 1+n2w 1)%w cap stride /\apart_insertion_layout t tab keys nodes ord(pos+n2w 1)%w size stride cap /\
(leaf_table_slot t tab 56 root \/leaf_table_slot t tab 56(next+n2w 1)%w) /\memaddrs t=memaddrs s.
Proof.
intros Lay Head KN Mapped Nx Ps Small Live O Ln Lp Bb Root M T Bit V N P Run.
pose proof Lay as(Dist & KH & _ & Width & _ & Rk & _ & _ & _ & Ns & _).
pose proof Dist as(Rt & Rn & Ro & NH & OH & NO).
assert(Sep:nodes_separate tab nodes cap)by(unfold nodes_separate;unfold segment_apart in NH;lia).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply offset_equal in E;[contradiction|change(dimword 64) with 18446744073709551616;lia..]. }
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Bits:w2n bit<=w2n(n2w size*n2w 8:word 64))by lia.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:w2n next<=cap)by lia.
assert(LiveB:forall i,live i ->w2n i<=cap /\i<>next)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
pose proof(leaf_linked entry z tab next size stride keys nodes ord pos cap value id _ live tag M eq_refl eq_refl Head B Ps Lay KN LiveB O Call) as Lz.
destruct(in_capacity_apart_leaf_layout entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(V24 & _ & -> & Gz & Next & Layout).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dz.
destruct(distinct_leaf_addresses tab nodes ord cap next pos Dist B ltac:(lia))as(Hd & Ho & _).
assert(R56:leaf_table_slot z tab 56 root).
{ split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dz;exact(proj1 Root)|].
unfold gas_cell;rewrite(apart_unused_leaf entry z tab next size stride keys nodes ord pos cap value(ValWord next) M eq_refl eq_refl Head B Ps Lay Call);[exact(proj2 Root)| | | | |].
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
rewrite frame_slot_offset by lia;unfold segment_apart in KH;destruct KH as[KH|KH];[left;lia|right;nia].
- intros(off & In & Eq);refine(Hd 56(n2w off)ltac:(lia) _ Eq);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(off<18446744073709551616);cbn in In;lia].
- exact(Ho 56 ltac:(lia)).
- exact(Off 56 24 ltac:(lia) ltac:(lia) ltac:(lia)).
- exact(Off 56 64 ltac:(lia) ltac:(lia) ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs2 & pc2 & ls2 & sh2 & id2 & z2 & fin2 & Args2 & Look2 & Call2 & Tail2 & ->).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")bit)by(apply bind_other;[discriminate|exact Bit]).
cbn [extra.OPT_MMAP eval] in Args2;rewrite Tp,Dp in Args2;injection Args2 as <-.
assert(Fn2:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
assert(Cp:code pre=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
unfold lookup_code in Look2;rewrite Cp,Fn2 in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(entry2:=st) in * end.
assert(Head2:unused_node_header entry2 tab(next+n2w 1)%w(n2w cap))by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Nsz & _).
assert(Ns2:leaf_table_slot entry2 tab 40 nodes)by exact Nsz.
assert(Bw:w2n(next+n2w 1)%w<=w2n(n2w cap:word 64))by(rewrite Ni,w2n_n2w,N.mod_small by exact Small;lia).
destruct(unused_internal_words entry2 z2 tab nodes(next+n2w 1)%w(n2w cap)bit id2 Cp eq_refl eq_refl Head2 Bw Ns2 Call2)as(-> & Words).
pose proof(proj1(evaluate_invariants _ _ _ _ Call2)) as Dz2.
assert(LiveB2:forall i,live i ->w2n i<=cap /\i<>(next+n2w 1)%w)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
destruct(internal_linked entry2 z2 tab nodes(next+n2w 1)%w(n2w cap)bit cap _ _ live tag Cp eq_refl eq_refl Head2 Bw Ns2 Sep ltac:(lia) LiveB2
ltac:(change(memaddrs z(node_field_word nodes(next+n2w 1)%w(n2w 24)));rewrite Dz;exact(Mapped(next+n2w 1)%w 24 ltac:(lia) ltac:(cbn;auto 6))) Lz Call2)as(_ & Lz2 & Vni).
assert(HdrKeep:forall off,off<88 ->off<>64 ->memory z2(tab+n2w off)%w=memory z(tab+n2w off)%w).
{ intros off Oo D;rewrite Words,initialized_word_elsewhere.
- destruct(decide _)as[E|_];[exfalso;exact(Off off 64 Oo ltac:(lia) D E)|reflexivity].
- intros(k & In & E);destruct(distinct_leaf_addresses tab nodes ord cap(next+n2w 1)%w pos Dist ltac:(lia) ltac:(lia))as(Hd1 & _ & _).
refine(Hd1 off(n2w k)Oo _ E);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]. }
assert(N64:memory z2(tab+n2w 64)%w=panSem.Word(next+n2w 1+n2w 1)%w).
{ rewrite Words,initialized_word_elsewhere;[destruct(decide _)as[_|Ne];[reflexivity|contradiction]|].
intros(k & In & E);destruct(distinct_leaf_addresses tab nodes ord cap(next+n2w 1)%w pos Dist ltac:(lia) ltac:(lia))as(Hd1 & _ & _).
refine(Hd1 64(n2w k)ltac:(lia) _ E);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]. }
assert(Vnl:valid_field z2 nodes next 24(n2w size*n2w 8)%w).
{ destruct V24 as(V24 & M24);split;[unfold node_link;rewrite Words,initialized_word_elsewhere|change(memaddrs z2(node_field_word nodes next(n2w 24)));rewrite Dz2;exact M24].
- destruct(decide _)as[E|_];[exfalso;exact(Hd 64(n2w 24)ltac:(lia) ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(24<18446744073709551616);lia])(eq_sym E))|exact V24].
- intros(k & In & E);destruct(node_field_unique nodes next(next+n2w 1)%w cap 24 k Rn B ltac:(lia) ltac:(lia) ltac:(cbn in In;lia) E)as(Ej & _).
apply(f_equal w2n)in Ej;lia. }
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Tp2:has_word pre2(strlit "t")tab)by(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ns3:leaf_table_slot pre2 tab 40 nodes).
{ split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2;exact(proj1 Ns2)|unfold gas_cell;change(memory z2(tab+n2w 40)%w=panSem.Word nodes);rewrite HdrKeep by lia;exact(proj2 Ns2)]. }
assert(Bn:w2n n<=cap)by(destruct(Live n Ln);lia).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|destruct(Live p L);lia]).
assert(Mi:forall k,List.In k[0;8;16;24] ->memaddrs pre2(node_field_word nodes(next+n2w 1)%w(n2w k))).
{ intros k In;change(memaddrs z2(node_field_word nodes(next+n2w 1)%w(n2w k)));rewrite Dz2;change(memaddrs z(node_field_word nodes(next+n2w 1)%w(n2w k)));rewrite Dz;exact(Mapped(next+n2w 1)%w k ltac:(lia) In). }
assert(NiNl:(next+n2w 1)%w<>next)by(intro E;apply(f_equal w2n)in E;lia).
assert(NiN:(next+n2w 1)%w<>n)by(intro E;destruct(Live n Ln);apply(f_equal w2n)in E;lia).
assert(NlN:next<>n)by(intro E;destruct(Live n Ln);subst;lia).
assert(NiP:(next+n2w 1)%w<>p)by(intro E;destruct Lp as[->|L];apply(f_equal w2n)in E;[change(w2n(n2w 0:word 64))with 0 in E;lia|destruct(Live p L);lia]).
assert(FNi:~live(next+n2w 1)%w)by(intro L;destruct(Live _ L);lia).
assert(FNl:~live next)by(intro L;destruct(Live _ L);lia).
assert(LzP:linked_nodes pre2 nodes(n2w size*n2w 8)%w live tag)by exact Lz2.
assert(VniP:valid_field pre2 nodes(next+n2w 1)%w 24 bit)by exact Vni.
assert(VnlP:valid_field pre2 nodes next 24(n2w size*n2w 8)%w)by exact Vnl.
pose proof(relink_linked pre2 fin2 tab nodes cap(next+n2w 1)%w next n p bit(n2w size*n2w 8)%w live tag ret Sep ltac:(lia) B Bn Bp
NiNl NiN NlN NiP FNi FNl Ln(fun i L=>proj1(LiveB i L)) ltac:(intro E;rewrite E in Bb;lia) Bits LzP VniP VnlP(Mi 8 ltac:(cbn;auto))(Mi 16 ltac:(cbn;auto))
Tp2(header_read_at _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(bind_same _ _ _)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P) Tail2)as Lfin.
destruct(relink_header pre2 fin2 tab nodes cap(next+n2w 1)%w next n p ret Sep ltac:(lia) B Bn Bp Tp2(header_read_at _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(bind_same _ _ _)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P) Tail2)as(Dfin & Hkeep & R56').
assert(Dall:memaddrs fin2=memaddrs s)by(rewrite Dfin;change(memaddrs z2=memaddrs s);rewrite Dz2;exact Dz).
split;[exact Lfin|split;[|split;[|split;[|exact Dall]]]].
- apply(header_transfer z2 fin2);[rewrite Dfin;reflexivity|intros off In;rewrite Hkeep;[reflexivity|cbn in In;lia|cbn in In;lia]|].
intros off w Cases;split;[change(memaddrs z2(tab+n2w off)%w);rewrite Dz2;destruct Cases as[E|[E|[E|E]]];injection E as -> _;
first[exact(proj1(Next 72 _(or_introl eq_refl)))|exact(proj1(Next 64 _(or_intror(or_introl eq_refl))))|exact(proj1(Next 80 _(or_intror(or_intror(or_introl eq_refl)))))|exact(proj1(Next 8 _(or_intror(or_intror(or_intror eq_refl)))))]|].
unfold gas_cell;destruct Cases as[E|[E|[E|E]]];injection E as -> ->.
+ rewrite HdrKeep by lia;exact(proj2(Next 72 _(or_introl eq_refl))).
+ exact N64.
+ rewrite HdrKeep by lia;exact(proj2(Next 80 _(or_intror(or_intror(or_introl eq_refl))))).
+ rewrite HdrKeep by lia;exact(proj2(Next 8 _(or_intror(or_intror(or_intror eq_refl))))).
- apply(layout_transfer z fin2);[exact(eq_trans Dfin Dz2)|intros off In;rewrite Hkeep by(cbn in In;lia);change(memory z2(tab+n2w off)%w=memory z(tab+n2w off)%w);apply HdrKeep;cbn in In;lia|exact Layout].
- destruct R56' as[E|E];[left|right];(split;[change(memaddrs fin2(tab+n2w 56)%w);rewrite Dall;exact(proj1 Root)|unfold gas_cell]).
+ change(memory fin2(tab+n2w 56)%w=panSem.Word root);rewrite E;change(memory z2(tab+n2w 56)%w=panSem.Word root);rewrite HdrKeep by lia;exact(proj2 R56).
+ change(memory fin2(tab+n2w 56)%w=panSem.Word(next+n2w 1)%w);exact E.
Qed.

 
Lemma update_linked {F}(s t:state 64 F)(tab nodes leaf:word 64) cap value ret bits live tag:
nodes_separate tab nodes cap ->(forall i,live i ->w2n i<=cap) ->live leaf ->tag leaf=bits ->
eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "leaf")leaf ->eval s(Var Local(strlit "value"))=Some(Val value) ->
linked_nodes s nodes bits live tag ->evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
linked_nodes t nodes bits live tag /\memaddrs t=memaddrs s /\(forall off,off<88 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
Proof.
intros Sep Bound Ll Tl Ns L V O Run.
destruct(update_existing_footprint s t nodes leaf value ret Ns L V Run)as(Dom & Keep).
pose proof Sep as(_ & Rn & _).
split;[|split;[exact Dom|intros off Oo;apply Keep;intro E;
exact(header_outside_nodes tab nodes cap leaf(n2w 8)off Sep(Bound _ Ll) ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(8<18446744073709551616);lia]) Oo E)]].
intros i Li;destruct(O i Li)as((V24 & M24) & W & E).
assert(Bi:w2n i<=cap)by exact(Bound i Li).
assert(K24:memory t(node_field_word nodes i(n2w 24))=memory s(node_field_word nodes i(n2w 24))).
{ apply Keep;intro Eq;destruct(node_field_unique nodes i leaf cap 24 8 Rn Bi(Bound _ Ll) ltac:(lia) ltac:(lia) Eq)as(_ & X);discriminate X. }
split;[split;[unfold node_link;rewrite K24;exact V24|rewrite Dom;exact M24]|split;[exact W|intros Ne]].
assert(Ni:i<>leaf)by(intro;subst;contradiction).
destruct(E Ne)as(l & h & (Vl & Ml) & (Vh & Mh) & L1 & L2);exists l,h.
assert(Kk:forall k,k<32 ->memory t(node_field_word nodes i(n2w k))=memory s(node_field_word nodes i(n2w k))).
{ intros k Kb;apply Keep;intro Eq;destruct(node_field_unique nodes i leaf cap k 8 Rn Bi(Bound _ Ll) Kb ltac:(lia) Eq)as(X & _);exact(Ni X). }
split;[split;[unfold node_link;rewrite Kk by lia;exact Vl|rewrite Dom;exact Ml]|split;[split;[unfold node_link;rewrite Kk by lia;exact Vh|rewrite Dom;exact Mh]|auto]].
Qed.

Definition linked_post {F}(t:state 64 F) tab keys nodes ord pos next root size stride cap live tag:=
linked_nodes t nodes(n2w size*n2w 8)%w live tag /\node_header t tab(n2w 0)next cap stride /\
apart_insertion_layout t tab keys nodes ord pos size stride cap /\leaf_table_slot t tab 56 root.

 
Lemma comparison_post {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka:word 64) live tag size stride cap value ret:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->
leaf_table_slot s tab 56 root ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord ka) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->has_word s(strlit "leaf")leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
(linked_post t tab keys nodes ord pos next root size stride cap live tag \/
exists bit root',w2n bit<size*8 /\(root'=root \/root'=(next+n2w 1)%w) /\
linked_post t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride cap
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Live O Lr Rs Ll Tl M T K A Len Width L V Run.
pose proof Lay as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof Dist as(Rt & Rn & _ & NH & _).
assert(Sep:nodes_separate tab nodes cap)by(unfold nodes_separate;unfold segment_apart in NH;lia).
assert(Bound:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
destruct(compared_access_path s t ka b size ret M K A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Dsm & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(update_linked pre fin tab nodes leaf cap value ret _ live tag Sep Bound Ll Tl(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
ltac:(apply bind_other;[discriminate|exact L]) ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) O Up)
as(Lf & Df & Hf).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(state_frame t)=memaddrs s);rewrite Frame;exact Df).
split;[exact Dt|left].
change(linked_post(state_frame t)tab keys nodes ord pos next root size stride cap live tag);rewrite Frame.
split;[exact Lf|split;[|split]].
+ apply(header_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Head].
+ apply(layout_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Lay].
+ split;[change(memaddrs fin(tab+n2w 56)%w);rewrite Df;exact(proj1 Rs)|unfold gas_cell;change(memory fin(tab+n2w 56)%w=panSem.Word root);rewrite Hf by lia;exact(proj2 Rs)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(insertion_setup_linked pre fin insertion_allocations nodes root(n2w size*n2w 8)%w live tag d ret O Lr
ltac:(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) ltac:(rewrite Bits;lia)
(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) New)
as(u & fin2 & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Tu:has_word u(strlit "t")tab)by(unfold has_word;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:has_word u(strlit "d")d)by(unfold has_word;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
destruct(allocation_pair_linked u fin2 tab keys nodes ord pos next i p d root size stride cap value ret live tag
ltac:(change(apart_insertion_layout(state_frame u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)
ltac:(change(node_header(state_frame u)tab(n2w 0)next cap stride);rewrite Fr;exact Head) KN
ltac:(intros j k Bj In;change(memaddrs(state_frame u)(node_field_word nodes j(n2w k)));rewrite Fr;exact(Mapped j k Bj In))
Nx Ps Small Live ltac:(change(linked_nodes(state_frame u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)
Li Lp ltac:(rewrite Bits;lia) ltac:(change(leaf_table_slot(state_frame u)tab 56 root);rewrite Fr;exact Rs)
Mu Tu Du Vu I P Tail)as(Lf & Hf & Yf & Rf & Df).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(state_frame t)=memaddrs s);rewrite Frame,<-End;change(memaddrs fin2=memaddrs s);rewrite Df;change(memaddrs(state_frame u)=memaddrs(state_frame s));rewrite Fr;reflexivity).
split;[exact Dt|right].
destruct Rf as[Rf|Rf];[exists d,root|exists d,(next+n2w 1)%w];(split;[exact Dsm|split;[auto|]]).
+ change(linked_post(state_frame t)tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root size stride cap
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;
exact(conj Lf(conj Hf(conj Yf Rf))).
+ change(linked_post(state_frame t)tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w(next+n2w 1)%w size stride cap
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;
exact(conj Lf(conj Hf(conj Yf Rf))).
Qed.

Theorem populated_set_post {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64) live tag size stride cap value ret:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->
leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
(linked_post t tab keys nodes ord pos next root size stride cap live tag \/
exists bit root',w2n bit<size*8 /\(root'=root \/root'=(next+n2w 1)%w) /\
linked_post t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride cap
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Width Live O Lr Rs M T K V Run.
assert(B:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i Li E;destruct(Live i Li);subst;change(w2n(n2w 0:word 64))with 0 in *;lia).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_linked_result entry z tab (n2w size) nodes root live tag val eq_refl Len Ns Rs O Lr Call) as (leaf & -> & Valid & Tag).
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(Lf:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in End;cbn [evaluate_body zero_leaf_guard eval] in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(set_comparison,st0)=(Some(panSem.Return ret),last)) in End.

assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(state_frame st0));rewrite F0;exact M).
assert(Tg:tag leaf=(n2w size*n2w 8)%w)by(destruct Tag as[E|E];[exfalso;exact(NZ leaf Valid E)|exact E]).
assert(Ds0:memaddrs st0=memaddrs s)by(change(memaddrs(state_frame st0)=memaddrs(state_frame s));rewrite F0;reflexivity).
destruct(comparison_post st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w live tag size stride cap value ret
ltac:(change(apart_insertion_layout(state_frame st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head) KN
ltac:(intros j k Bj In;rewrite Ds0;exact(Mapped j k Bj In)) Nx Ps Small Bsz Live
ltac:(change(linked_nodes(state_frame st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O) Lr
ltac:(change(leaf_table_slot(state_frame st0)tab 56 root);rewrite F0;exact Rs) Valid Tg Mst
ltac:(unfold st0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl)
ltac:(unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K) Adr
ltac:(unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) Width Lf
ltac:(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V) End)as(Dl & Post).
split;[change(memaddrs last=memaddrs s);rewrite Dl;exact Ds0|exact Post].
Qed.

 
Lemma first_insert_post {F}(s t:state 64 F)(tab next keys nodes ord pos:word 64) size stride cap value ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
linked_post t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1)%w next size stride cap(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w).
Proof.
intros M T V Head Ix Bound Layout Run.
pose proof Layout as(Dist & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_apart_leaf_layout entry z tab next size stride keys nodes ord pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(V24 & _ & -> & _ & Next & Lay1).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail) as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put) as(D56 & Slot & Else).
pose proof(proj1(evaluate_invariants _ _ _ _ Put)) as Dp.
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate].
destruct(distinct_leaf_addresses tab nodes ord cap next pos Dist Ix ltac:(lia))as(Hd & _ & _).
pose proof Dist as(Rt & _).
assert(Off:forall a,a<88 ->a<>56 ->(tab+n2w a)%w<>(tab+n2w 56)%w).
{ intros a Aa D E;apply offset_equal in E;[contradiction|change(dimword 64) with 18446744073709551616;lia..]. }
assert(Dall:memaddrs post=memaddrs s)by(rewrite Dp;exact Dz).
change(memaddrs post=memaddrs s /\linked_post post tab keys nodes ord(pos+n2w 1)%w(next+n2w 1)%w next size stride cap(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)).
split;[exact Dall|split;[|split;[|split]]].
- intros i ->;split;[split;[unfold node_link;rewrite Else;[exact(proj1 V24)|exact(fun E=>Hd 56(n2w 24)ltac:(lia) ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(24<18446744073709551616);lia])(eq_sym E))]|rewrite Dp;exact(proj2 V24)]|split;[lia|intros Ne;contradiction]].
- apply(header_transfer z post);[exact Dp|intros off In;apply Else;apply Off;cbn in In;lia|exact Next].
- apply(layout_transfer z post);[exact Dp|intros off In;apply Else;apply Off;cbn in In;lia|exact Lay1].
- split;[change(memaddrs post(tab+n2w 56)%w);rewrite Dp;exact D56|exact Slot].
Qed.

Theorem empty_set_post {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
linked_post t tab keys nodes order(pos+n2w 1)%w(idx+n2w 1)%w idx size stride cap(fun i=>i=idx)(fun _=>(n2w size*n2w 8)%w).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:apart_insertion_layout st0 tab keys nodes order pos size stride cap) by
(change(apart_insertion_layout z tab keys nodes order pos size stride cap);unfold apart_insertion_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
destruct(first_insert_post st0 fin tab idx keys nodes order pos size stride cap value ret(mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R)as(Df & Post).
split;[change(memaddrs fin=memaddrs s);rewrite Df;exact Dom|exact Post].
Qed.

Lemma linked_iff {F}(s:state 64 F) nodes bits live live' tag tag':
(forall i,live' i <->live i) ->(forall i,live i ->tag' i=tag i) ->
linked_nodes s nodes bits live tag ->linked_nodes s nodes bits live' tag'.
Proof.
intros Eq Tg O i L';apply Eq in L';destruct(O i L')as(V & W & E);rewrite Tg by exact L'.
split;[exact V|split;[exact W|intros Ne;destruct(E Ne)as(l & h & A & B & C & D);exists l,h;exact(conj A(conj B(conj(proj2(Eq l)C)(proj2(Eq h)D))))]].
Qed.

 
Definition linked_table {F}(s:state 64 F) tab keys nodes ord size stride cap:=
exists pos next root tag,linked_post s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag /\
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) /\
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) /\
((w2n next=1 /\root=n2w 0 /\w2n pos=0) \/(0<w2n root<w2n next /\w2n next=2*w2n pos)) /\
w2n next<=cap /\N.Even cap /\cap<dimword 64 /\size*8<dimword 64 /\(size=20 \/size=52).

Lemma plus_one_word(w:word 64) n:w2n w+1<n ->n<=dimword 64 ->w2n(w+n2w 1)%w=w2n w+1.
Proof. intros B D;rewrite<-(n2w_w2n w)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. Qed.

Lemma word_eq_w2n(a b:word 64):w2n a=w2n b ->a=b.
Proof. intros E;rewrite<-(n2w_w2n a),<-(n2w_w2n b),E;reflexivity. Qed.

 
Theorem linked_set_step {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64) tag size stride cap value ret:
linked_post s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
((w2n next=1 /\root=n2w 0 /\w2n pos=0) \/(0<w2n root<w2n next /\w2n next=2*w2n pos)) ->
w2n next<cap ->N.Even cap ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\linked_table t tab keys nodes ord size stride cap.
Proof.
intros(O & Head & Lay & Rs) KN Mapped Shape Below Ev Small Bsz Width M T K V Run.
destruct Ev as(h & Ch).
assert(Mt:forall u:state 64 F,memaddrs u=memaddrs s ->forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs u(node_field_word nodes i(n2w k)))
by(intros u D i k Bi In;rewrite D;exact(Mapped i k Bi In)).
destruct Shape as[(N1 & R0 & P0)|(Rr & Np)].
- subst root.
assert(Pc:w2n pos<cap)by lia.
destruct(empty_set_post s t tab next size stride keys nodes ord pos cap value ret M T V(proj2 Rs) Head ltac:(lia) Pc Lay Run)as(Dt & Post).
split;[exact Dt|].
assert(Nx:w2n(next+n2w 1)%w=2)by(rewrite plus_one_word with(n:=dimword 64);lia).
assert(Px:w2n(pos+n2w 1)%w=1)by(rewrite plus_one_word with(n:=dimword 64);lia).
exists(pos+n2w 1)%w,(next+n2w 1)%w,next,(fun _=>(n2w size*n2w 8)%w).
destruct Post as(Ot & Ht & Lt & St).
split;[split;[|exact(conj Ht(conj Lt St))]|].
+ apply(linked_iff t nodes _(fun i=>i=next)_(fun _=>(n2w size*n2w 8)%w));[|reflexivity|exact Ot].
intros i;rewrite Nx;split;[intros B;apply word_eq_w2n;lia|intros ->;lia].
+ split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[lia|lia]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]].
- assert(Nx1:w2n next+1<=cap)by lia.
assert(Pc:w2n pos<cap)by lia.
destruct(populated_set_post s t tab keys nodes ord pos next root b(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped Nx1 Pc Small Bsz Width
ltac:(intros i L;exact L) O Rr Rs M T K V Run)as(Dt & [Same|(bit & root' & Bb & Rr' & Post)]);split;try exact Dt.
+ exists pos,next,root,tag;split;[exact Same|split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[exact Rr|exact Np]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]]].
+ assert(Even2:w2n next+2<=cap)by lia.
assert(N1:w2n(next+n2w 1)%w=w2n next+1)by(apply plus_one_word with(n:=dimword 64);lia).
assert(N2:w2n(next+n2w 1+n2w 1)%w=w2n next+2)by(rewrite plus_one_word with(n:=dimword 64);try rewrite N1;lia).
assert(Px:w2n(pos+n2w 1)%w=w2n pos+1)by(apply plus_one_word with(n:=dimword 64);lia).
exists(pos+n2w 1)%w,(next+n2w 1+n2w 1)%w,root',(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w).
destruct Post as(Ot & Ht & Lt & St).
split;[split;[|exact(conj Ht(conj Lt St))]|].
* apply(linked_iff t nodes _(inserted_live(fun i=>0<w2n i<w2n next)(next+n2w 1)%w next)_(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w));[|reflexivity|exact Ot].
intros i;unfold inserted_live;rewrite N2;split.
{ intros B;destruct(N.lt_ge_cases(w2n i)(w2n next))as[Lt'|Ge];[left;lia|right].
destruct(N.eq_dec(w2n i)(w2n next))as[E|Ne];[right;exact(word_eq_w2n _ _ E)|left;apply word_eq_w2n;lia]. }
{ intros[B|[->| ->]];lia. }
* split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[destruct Rr' as[->| ->];lia|lia]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]].
Qed.
End QNb.

Module QQj.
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
Import alignment.

Import Qc6.
Import QTR QUx QhP Qba.
Import Qad Q4Z Qae QgE Qi6 QUs Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qs6 Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu QQ Q2s QfT QdA.
Import Parameters SourceSemantics.
Import Qkb Qjp Q5c QjT QcV QaZ Q5S.

Import Q3S QF3 Q4G Qsy Q3e QNb QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.

 
Lemma disjoint_node_array_down blocks(src dst:word 64):
w2n dst+32*blocks<=w2n src ->w2n src+32*blocks<=dimword 64 ->disjoint_array_words blocks src dst.
Proof.
intros Before Room j k J K Same;apply(f_equal w2n) in Same;rewrite !frame_slot_offset in Same by lia;lia.
Qed.



Lemma node_array_copy_any {F}(s t:state 64 F) de se ne(src dst:word 64) blocks:
code s=guest_table ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
eval s ne=Some(ValWord(n2w(32*blocks))) ->32*blocks+32<dimword 64 ->
aligned 3 src ->aligned 3 dst ->disjoint_array_words blocks src dst ->w2n dst+32*blocks<dimword 64 ->
evaluate(copy_call de se ne,s)=(None,t) ->
forall i lane,w2n i<blocks ->lane<4 ->memory t(node_field_word dst i(n2w(8*lane)))=memory s(node_field_word src i(n2w(8*lane))).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(ordinary_call_exit _ _ _ _ _ Run I) as (vs & pc & ls & sh & rv & u & Args & L & Call & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite D,S,N in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
destruct(aligned_array_copy blocks Size entry u src dst rv eq_refl eq_refl eq_refl As Ad Apart Room Call) as (_ & Target).
intros i lane I L;change(memory u(node_field_word dst i(n2w(8*lane)))=memory s(node_field_word src i(n2w(8*lane)))).
rewrite !array_field_address,Target by lia;reflexivity.
Qed.

Lemma heap_bind_domain {F} k e q (s t:state 64 F) p bytes ret:
code s=guest_table -> heap_ptr_at s p -> w2n p<=w2n heap_limit -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One (strlit "alloc") [e] q,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) next,next=heap_next p bytes /\locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=guest_table /\ heap_ptr_at entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n heap_limit /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t /\globals final=globals t /\memaddrs entry=memaddrs s.
Proof.
intros C Hp Fit V E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct (heap_alloc_return st z bytes val C ltac:(reflexivity) Alloc)
as (base & Start & Room & Lim & -> & Mem & G) end.
change (heap_ptr_at s base) in Start;unfold heap_ptr_at in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(heap_next p bytes) end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans (evaluate_code_invariant _ _ _ _ Alloc) C).
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
- exact(proj1(evaluate_invariants _ _ _ _ Alloc)).
Qed.
 
Lemma grow_stage_frame {F} key off width q cap stride d(s t:state 64 F)(tab heap:word 64) ret:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->(forall s:state 64 F,growth_locals s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->w2n tab+88<=dimword 64 ->
growth_entry_any s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(u v w fin:state 64 F),growth_entry_any w tab next cap stride /\next=heap_next heap(n2w((2*cap+1)*d)) /\
w2n heap+(2*cap+1)*d<=w2n next /\memory u=memory s /\has_word u key heap /\has_word u(strlit "t")tab /\code u=guest_table /\growth_locals u cap stride /\
evaluate(copy_call(Var Local key)(table_arg off)(grow_amount(strlit "nodecap")width),u)=(None,v) /\
(forall a,a<>(tab+n2w off)%w ->memory w a=memory v a) /\memory w(tab+n2w off)%w=panSem.Word heap /\
unchanged_around_bytes u v(w2n heap)((cap+1)*d) /\memaddrs u=memaddrs s /\memaddrs w=memaddrs s /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t /\globals fin=globals t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small Rt(Code & T & Loc & N & Hp & Limit) E.
destruct(heap_bind_domain key _ _ s t heap _ ret Code Hp Limit(growth_amount_named _ _ _ _ _ N(Width _ Loc)) E)
as(u & fin & next & Nx & Lu & Mu & Cu & Hu & Space & Lim & Run & Result & Gres & Du).
assert(U:has_word u(strlit "t")tab /\growth_locals u cap stride /\has_word u(strlit "ncap")(n2w(2*cap)) /\has_word u key heap).
{ destruct Loc as(Old & Str);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu & Locu & Nu & Dest).
destruct(seq_return_after _ _ _ _ _(frame_statement_exit(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key)(table_arg off)_ heap((cap+1)*d)Cu Dest(grow_amount_eval _ _ _ _(proj1 Locu)(Width _ Locu))Small Room Copy)as(Lv & Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ copy_globals_env(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:has_word v(strlit "t")tab)by(unfold has_word;rewrite Lv;exact Tu).
assert(Dv:has_word v key heap)by(unfold has_word;rewrite Lv;exact Dest).
destruct(return_after_store _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(stored_word _ _ _(Var Local key)_ _(increment_eval v _ _(n2w off)Tv)Dv Put)as(_ & Slot & Other).
destruct(store_keeps_bindings _ _ _ _ Put)as(Lw & Gw).
assert(Tw:has_word w(strlit "t")tab)by(unfold has_word;rewrite Lw;exact Tv).
assert(Locw:growth_locals w cap stride)by(unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu).
assert(Nw:has_word w(strlit "ncap")(n2w(2*cap)))by(unfold has_word;rewrite Lw,Lv;exact Nu).
assert(Hw:heap_ptr_at w next)by(unfold heap_ptr_at;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Dw:memaddrs w=memaddrs s)by(rewrite(proj1(evaluate_invariants _ _ _ _ Put)),(proj1(evaluate_invariants _ _ _ _ Copy));exact Du).
exists next,u,v,w,fin.
exact(conj (conj Cw (conj Tw (conj Locw (conj Nw (conj Hw Lim))))) (conj Nx (conj Space (conj Mu (conj Dest (conj Tu (conj Cu (conj Locu (conj Copy (conj Other (conj Slot (conj Outside (conj Du (conj Dw (conj End (conj Result Gres)))))))))))))))).
Qed.

Lemma grow_finish_globals {F}(s t:state 64 F) ret:evaluate(grow_finish,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros E;destruct(return_after_store _ _ _ _ _ _ E) as (u & First & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail) as (z & Put & Ret).
rewrite(return_zero_state _ _ _ Ret);cbn[globals empty_locals set_locals].
rewrite(proj2(store_keeps_bindings _ _ _ _ Put)),(proj2(store_keeps_bindings _ _ _ _ First));reflexivity.
Qed.

 
Theorem grow_copy_above {F}(s t:state 64 F)(tab heap nodes:word 64) cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->
leaf_table_slot s tab 80(n2w cap) ->leaf_table_slot s tab 8(n2w stride) ->leaf_table_slot s tab 40 nodes ->
aligned 3 nodes ->segment_apart tab 88 nodes((cap+1)*32) ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
exists ns os hp,memory t(tab+n2w 32)%w=panSem.Word heap /\memory t(tab+n2w 40)%w=panSem.Word ns /\memory t(tab+n2w 48)%w=panSem.Word os /\
w2n heap+(2*cap+1)*stride<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n os /\w2n os+(2*cap+1)*8<=w2n hp /\w2n hp<=w2n heap_limit /\
aligned 3 ns /\aligned 3 os /\aligned 3 hp /\heap_ptr_at t hp /\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(node_field_word ns i(n2w(8*lane)))=memory s(node_field_word nodes i(n2w(8*lane)))).
Proof.
intros Code T Hp Lim Hi Rt(D80 & C80)(D8 & C8)(D40 & C40) An NH Place Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D80 C80) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp D8 C8) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st) in End end.
assert(E0:growth_entry_any e0 tab heap cap stride).
{ unfold growth_entry_any,growth_locals,has_word,e0,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold grow_arrays in End.
destruct(grow_stage_frame(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl)) Rt E0 End)
as(n1 & u1 & v1 & w1 & f1 & E1 & Nx1 & Sp1 & Mu1 & Dk1 & Tu1 & Cu1 & Lu1 & Cp1 & Oth1 & Sl1 & Out1 & Du1 & Dw1 & End1 & R1 & G1).
destruct(grow_stage_frame(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl))) Rt E1 End1)
as(n2 & u2 & v2 & w2 & f2 & E2 & Nx2 & Sp2 & Mu2 & Dk2 & Tu2 & Cu2 & Lu2 & Cp2 & Oth2 & Sl2 & Out2 & Du2 & Dw2 & End2 & R2 & G2).
destruct(grow_stage_frame(strlit "order")48(panLang.Const(n2w 8))grow_finish cap stride 8 w2 f2 tab n2 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl))) Rt E2 End2)
as(n3 & u3 & v3 & w3 & f3 & E3 & Nx3 & Sp3 & Mu3 & Dk3 & Tu3 & Cu3 & Lu3 & Cp3 & Oth3 & Sl3 & Out3 & Du3 & Dw3 & End3 & R3 & G3).
pose proof E3 as(_ & _ & _ & _ & Hp3 & Lim3).
pose proof E2 as(_ & _ & _ & _ & _ & Lim2).
pose proof E1 as(_ & _ & _ & _ & _ & Lim1).
assert(An1:aligned 3 n1)by(rewrite Nx1;apply aligned_align).
assert(An2:aligned 3 n2)by(rewrite Nx2;apply aligned_align).
assert(An3:aligned 3 n3)by(rewrite Nx3;apply aligned_align).
assert(Rn:w2n nodes+(cap+1)*32<=dimword 64)by(destruct Place as[[_ P]|P];[exact P|pose proof(w2n_lt heap);lia]).
assert(Fw:forall i lane,w2n i<=cap ->lane<4 ->forall base:word 64,w2n base+(cap+1)*32<=dimword 64 ->
w2n(node_field_word base i(n2w(8*lane)))=w2n base+w2n i*32+8*lane).
{ intros i lane I L base B;rewrite(bounded_node_field base i(n2w(8*lane))cap B I);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(8*lane<18446744073709551616);lia]|rewrite w2n_n2w,N.mod_small;[lia|change(8*lane<18446744073709551616);lia]]. }
assert(Src:forall i lane,w2n i<=cap ->lane<4 ->memory w1(node_field_word nodes i(n2w(8*lane)))=memory s(node_field_word nodes i(n2w(8*lane)))).
{ intros i lane I L;pose proof(Fw i lane I L nodes Rn) as W.
rewrite Oth1,Out1,Mu1;[reflexivity| |].
- destruct Place as[[P _]|P];[right|left];lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite W,frame_slot_offset in Eq by lia;unfold segment_apart in NH;lia. }
assert(Disj:disjoint_array_words(cap+1)nodes n1).
{ destruct Place as[[P _]|P].
- apply disjoint_node_array_down;lia.
- apply disjoint_node_array_words;[lia|pose proof(w2n_lt heap_limit);lia]. }
clear Place NH.
assert(Fin:forall a,a<>(tab+n2w 16)%w ->a<>(tab+n2w 80)%w ->memory last a=memory w3 a).
{ intros a A16 A80;rewrite<-R1,<-R2,<-R3;exact(grow_finish_keep w3 f3 tab n3 cap stride ret E3 End3 a A16 A80). }
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D Eq;apply offset_equal in Eq;[contradiction|change(dimword 64) with 18446744073709551616;lia..]. }
assert(High:forall off,off<88 ->w2n heap_limit<=w2n(tab+n2w off)%w)by(intros off O;rewrite frame_slot_offset by lia;lia).
assert(Read40:eval u2(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at u2 tab 40 nodes Tu2);[rewrite Du2,Dw1;exact D40|].
pose proof(High 40 ltac:(lia)).
unfold gas_cell;rewrite Mu2;rewrite Oth1 by(apply Off;lia);rewrite Out1 by lia;rewrite Mu1;exact C40. }
assert(Amount:eval u2(grow_amount(strlit "nodecap")(panLang.Const(n2w 32)))=Some(ValWord(n2w(32*(cap+1))))).
{ rewrite N.mul_comm;exact(grow_amount_eval u2(panLang.Const(n2w 32))cap 32(proj1 Lu2)eq_refl). }
pose proof(node_array_copy_any u2 v2(Var Local(strlit "nodes"))(table_arg 40)_ nodes n1(cap+1)Cu2 Dk2 Read40 Amount ltac:(pose proof(Fits 32(or_intror(or_introl eq_refl)));lia)
An An1 Disj ltac:(pose proof(w2n_lt heap_limit);lia) Cp2) as Copied.
exists n1,n2,n3.
split;[|split;[|split;[|split;[lia|split;[lia|split;[lia|split;[exact Lim3|split;[exact An1|split;[exact An2|split;[exact An3|split]]]]]]]]]].
- pose proof(High 32 ltac:(lia));change(memory last(tab+n2w 32)%w=panSem.Word heap).
rewrite Fin by(apply Off;lia);rewrite Oth3 by(apply Off;lia);rewrite Out3 by lia;rewrite Mu3;rewrite Oth2 by(apply Off;lia);rewrite Out2 by lia;rewrite Mu2;exact Sl1.
- pose proof(High 40 ltac:(lia));change(memory last(tab+n2w 40)%w=panSem.Word n1).
rewrite Fin by(apply Off;lia);rewrite Oth3 by(apply Off;lia);rewrite Out3 by lia;rewrite Mu3;exact Sl2.
- change(memory last(tab+n2w 48)%w=panSem.Word n2);rewrite Fin by(apply Off;lia);exact Sl3.
- unfold heap_ptr_at;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord n3)).
rewrite<-G1,<-G2,<-G3,(grow_finish_globals w3 f3 ret End3);exact Hp3.
- intros i lane I L;pose proof(Fw i lane I L n1 ltac:(pose proof(w2n_lt heap_limit);lia)) as W.
assert(Ne:forall off,off<88 ->node_field_word n1 i(n2w(8*lane))<>(tab+n2w off)%w)
by(intros off O Eq;apply(f_equal w2n)in Eq;rewrite W,frame_slot_offset in Eq by lia;lia).
change(memory last(node_field_word n1 i(n2w(8*lane)))=memory s(node_field_word nodes i(n2w(8*lane)))).
rewrite Fin by(apply Ne;lia);rewrite Oth3 by(apply Ne;lia);rewrite Out3 by lia;rewrite Mu3;rewrite Oth2 by(apply Ne;lia).
rewrite(Copied i lane ltac:(lia) L),Mu2;exact(Src i lane I L).
Qed.

 
Lemma heap_node_field_domain(nodes i:word 64) cap k:sourceBase<=w2n nodes ->w2n nodes+(cap+1)*32<=2952790016 ->aligned 3 nodes=true ->
w2n i<=cap ->List.In k[0;8;16;24] ->ordinaryDomain(node_field_word nodes i(n2w k)).
Proof.
intros Lo Hi Al Ix K.
assert(Kb:k<32)by(cbn in K;lia).
assert(W:w2n(node_field_word nodes i(n2w k))=w2n nodes+w2n i*32+k).
{ rewrite(bounded_node_field nodes i(n2w k)cap);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]|change(dimword 64)with 18446744073709551616;lia|exact Ix|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]]. }
apply heap_word_access;[rewrite W;lia|rewrite W,scratch_val;lia|].
apply aligned_iff;rewrite W;apply aligned_iff in Al;change(w2n nodes mod 8=0)in Al;change((w2n nodes+w2n i*32+k)mod 8=0).
assert(K8:k mod 8=0)by(cbn in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
rewrite N.Div0.add_mod,(N.Div0.add_mod(w2n nodes)),Al,K8,N.add_0_l.
replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity.
Qed.

 
Lemma linked_moved {F}(s t:state 64 F) nodes ns bits live tag:
(forall j k,live j ->(k=8 \/k=16 \/k=24) ->memory t(node_field_word ns j(n2w k))=memory s(node_field_word nodes j(n2w k))) ->
(forall j k,live j ->(k=8 \/k=16 \/k=24) ->memaddrs t(node_field_word ns j(n2w k))) ->
linked_nodes s nodes bits live tag ->linked_nodes t ns bits live tag.
Proof.
intros Keep Dom O i L;destruct(O i L)as((V & _) & W & E).
split;[split;[unfold node_link;rewrite Keep by auto;exact V|apply Dom;auto]|split;[exact W|intros Ne]].
destruct(E Ne)as(l & h & (Vl & _) & (Vh & _) & Ll & Lh);exists l,h.
split;[split;[unfold node_link;rewrite Keep by auto;exact Vl|apply Dom;auto]|split;[split;[unfold node_link;rewrite Keep by auto;exact Vh|apply Dom;auto]|auto]].
Qed.

Definition grown_arrays {F}(t:state 64 F)(tab heap ns os hp:word 64) cap stride:=
memory t(tab+n2w 32)%w=panSem.Word heap /\memory t(tab+n2w 40)%w=panSem.Word ns /\memory t(tab+n2w 48)%w=panSem.Word os /\
w2n heap+(2*cap+1)*stride<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n os /\w2n os+(2*cap+1)*8<=w2n hp /\w2n hp<=w2n heap_limit /\
aligned 3 ns /\aligned 3 os /\aligned 3 hp /\heap_ptr_at t hp.

Lemma grow_call_copy {F}(s t:state 64 F)(tab heap nodes:word 64) cap stride:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->
leaf_table_slot s tab 80(n2w cap) ->leaf_table_slot s tab 8(n2w stride) ->leaf_table_slot s tab 40 nodes ->
aligned 3 nodes ->segment_apart tab 88 nodes((cap+1)*32) ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
exists ns os hp,grown_arrays t tab heap ns os hp cap stride /\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(node_field_word ns i(n2w(8*lane)))=memory s(node_field_word nodes i(n2w(8*lane)))).
Proof.
intros Code T Hp Lim Hi Rt S80 S8 S40 An NH Place Fit Large E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(grow_copy_above en mid tab heap nodes cap stride ret Code eq_refl Hp Lim Hi Rt S80 S8 S40 An NH Place Fit Large Body)
as(ns & os & hp & A & B & C & D & G & H & I & J & K & L & M & Copy).
exists ns,os,hp;exact(conj(conj A(conj B(conj C(conj D(conj G(conj H(conj I(conj J(conj K(conj L M))))))))))Copy).
Qed.

Lemma node_finish_globals {F}(s t:state 64 F) r:code s=guest_table ->evaluate(node_finish,s)=(r,t) ->globals t=globals s.
Proof. intros C E;exact(globals_check_sound _ copy_globals_env node_finish eq_refl s t _ C E). Qed.

 
Theorem new_node_grow_copy {F}(s t:state 64 F)(tab heap nodes next:word 64) cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->leaf_table_slot s tab 40 nodes ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->
aligned 3 nodes ->segment_apart tab 88 nodes((cap+1)*32) ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_header t tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\memaddrs t=memaddrs s /\
(forall off,List.In off[0;24;56] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,grown_arrays t tab heap ns os hp cap stride /\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(node_field_word ns i(n2w(8*lane)))=memory s(node_field_word nodes i(n2w(8*lane)))).
Proof.
intros Code T Head S40 Hp Lim Hi Rt Small Grow An NH Place Fit Large Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dall.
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
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert(I:has_word two(strlit "next")next) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard.
change(evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_header_above two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head(proj1 S40) Fit Large Guard)
as(Tu & Hu & _ & Frame).
destruct(grow_call_copy two u tab heap nodes cap stride Code T2 Hp Lim Hi Rt(conj Dc C)(conj Ds S)S40 An NH Place Fit Large Guard)
as(ns & os & hp & Arr & Copy).
destruct(finish_unused_header u finish tab next(2*cap)stride ret Tu Hu End)as(Ret & Hf).
pose proof(finish_node_footprint u finish tab next ret Tu(Hu 64 _ (or_intror(or_introl eq_refl))) End) as Fin.
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)Code).
pose proof(node_finish_globals u finish _ Cu End) as Gf.
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D Eq;apply offset_equal in Eq;[contradiction|change(dimword 64) with 18446744073709551616;lia..]. }
pose proof Arr as(A32 & A40 & A48 & B1 & B2 & B3 & B4 & Al1 & Al2 & Al3 & Hpu).
change(ret=ValWord next /\node_header finish tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\memaddrs finish=memaddrs s /\
(forall off,List.In off[0;24;56] ->memory finish(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,grown_arrays finish tab heap ns os hp cap stride /\
(forall i lane,w2n i<=cap ->lane<4 ->memory finish(node_field_word ns i(n2w(8*lane)))=memory s(node_field_word nodes i(n2w(8*lane))))).
split;[exact Ret|split;[exact Hf|split;[exact Dall|split]]].
- intros off In;rewrite Fin by(apply Off;cbn in In;lia).
change(memory u(tab+n2w off)%w=memory two(tab+n2w off)%w);apply Frame;[rewrite frame_slot_offset by(cbn in In;lia);lia|].
intros o O;apply Off;unfold growth_header_offset in O;cbn in In;lia.
- exists ns,os,hp;split.
+ refine(conj _ (conj _ (conj _ (conj B1 (conj B2 (conj B3 (conj B4 (conj Al1 (conj Al2 (conj Al3 _)))))))))).
* rewrite Fin by(apply Off;lia);exact A32.
* rewrite Fin by(apply Off;lia);exact A40.
* rewrite Fin by(apply Off;lia);exact A48.
* unfold heap_ptr_at;rewrite Gf;exact Hpu.
+ intros i lane I L;rewrite Fin;[exact(Copy i lane I L)|].
intro Eq;apply(f_equal w2n)in Eq.
rewrite(bounded_node_field ns i(n2w(8*lane))(2*cap))in Eq;[|pose proof(w2n_lt heap_limit);lia|lia|rewrite w2n_n2w,N.mod_small;[lia|change(8*lane<18446744073709551616);lia]].
rewrite frame_slot_offset in Eq by lia;rewrite w2n_n2w,N.mod_small in Eq by(change(8*lane<18446744073709551616);lia);pose proof(w2n_lt heap_limit);lia.
Qed.

 
Theorem new_internal_grow_copy {F}(s t:state 64 F)(tab heap nodes next bit:word 64) cap stride ret bits live tag:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)next cap stride ->leaf_table_slot s tab 40 nodes ->
heap_ptr_at s heap ->sourceBase<=w2n heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->
cap<w2n next ->w2n next<=2*cap ->2*cap<dimword 64 ->
aligned 3 nodes ->segment_apart tab 88 nodes((cap+1)*32) ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
(forall i,live i ->w2n i<=cap) ->linked_nodes s nodes bits live tag ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_header t tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\memaddrs t=memaddrs s /\
(forall off,List.In off[0;24;56] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,grown_arrays t tab heap ns os hp cap stride /\linked_nodes t ns bits live tag /\
valid_field t ns next 24 bit /\(forall k,List.In k[0;8;16;24] ->memaddrs t(node_field_word ns next(n2w k))).
Proof.
intros M T Bit Head S40 Hp Base Lim Hi Rt Grow Bn Small An NH Place Fit Large Bound O Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
destruct(new_node_grow_copy entry z tab heap nodes next cap stride id(proj1 M) eq_refl Head S40 Hp Lim Hi Rt ltac:(lia) Grow An NH Place Fit Large Node)
as(-> & Hz & Dz & Kz & ns & os & hp & Arr & Copy).
pose proof Arr as(A32 & A40 & A48 & B1 & B2 & B3 & B4 & Al1 & Al2 & Al3 & Hpz).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Nsp:leaf_table_slot pre tab 40 ns).
{ split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact(proj1 S40)|exact A40]. }
destruct(initialize_internal_effect pre fin tab ns next bit ret Tp (bind_same _ _ _) Bp Nsp Tail) as(Id & Doms & Writes).
pose proof(proj1(evaluate_invariants _ _ _ _ Tail)) as Dfin.
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
assert(Out:forall c,w2n heap_limit<=w2n c ->~internal_cells ns next c).
{ intros c High(k & In & E);subst c;rewrite(bounded_node_field ns next(n2w k)(2*cap) Rn Bn)in High;
[rewrite w2n_n2w,N.mod_small in High;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]|rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]]. }
assert(Hfield:forall off,off<88 ->w2n heap_limit<=w2n(tab+n2w off)%w)by(intros off Oo;rewrite frame_slot_offset by lia;lia).
assert(Dall:memaddrs fin=memaddrs s)by(rewrite Dfin;exact Dz).
change(ret=ValWord next /\node_header fin tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\memaddrs fin=memaddrs s /\
(forall off,List.In off[0;24;56] ->memory fin(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,grown_arrays fin tab heap ns os hp cap stride /\linked_nodes fin ns bits live tag /\
valid_field fin ns next 24 bit /\(forall k,List.In k[0;8;16;24] ->memaddrs fin(node_field_word ns next(n2w k)))).
assert(HK:forall off,off<88 ->memory fin(tab+n2w off)%w=memory z(tab+n2w off)%w)
by(intros off Oo;rewrite Writes,initialized_word_elsewhere by exact(Out _(Hfield off Oo));reflexivity).
split;[exact Id|split;[|split;[exact Dall|split]]].
- apply(header_transfer z fin);[exact Dfin|intros off In;apply HK;cbn in In;lia|exact Hz].
- intros off In;rewrite HK by(cbn in In;lia);exact(Kz off In).
- assert(Cp:code pre=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Node)(proj1 M)).
pose proof(globals_check_sound _ copy_globals_env internal_after_alloc eq_refl pre fin _ Cp Tail) as Gfin.
exists ns,os,hp;split;[|split;[|split]].
+ refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _))))))))));
[rewrite HK by lia;exact A32|rewrite HK by lia;exact A40|rewrite HK by lia;exact A48|unfold heap_ptr_at;rewrite Gfin;exact Hpz].
+ apply(linked_moved s fin nodes ns bits live tag);[|intros j k Lj K|exact O].
* intros j k Lj K.
assert(Bj:w2n j<=cap)by exact(Bound j Lj).
assert(Nj:~internal_cells ns next(node_field_word ns j(n2w k))).
{ intros(o & In & E);destruct(node_field_unique ns j next(2*cap)k o Rn ltac:(lia) Bn ltac:(lia) ltac:(cbn in In;lia) E)as(Ej & _);subst j;lia. }
rewrite Writes,initialized_word_elsewhere by exact Nj.
change(memory z(node_field_word ns j(n2w k))=memory s(node_field_word nodes j(n2w k))).
destruct K as[->|[->| ->]];[exact(Copy j 1 Bj ltac:(lia))|exact(Copy j 2 Bj ltac:(lia))|exact(Copy j 3 Bj ltac:(lia))].
* rewrite Dall,(proj2 M);apply(heap_node_field_domain ns j(2*cap)k);[lia|rewrite<-limit_val;lia|exact Al1|pose proof(Bound j Lj);lia|destruct K as[->|[->| ->]];cbn;auto].
+ split;[unfold node_link;rewrite Writes;unfold initialized_word,internal_fields|rewrite Dfin;exact(Doms 24 ltac:(cbn;auto 5))].
destruct(decide(_=node_field_word ns next(n2w 24)))as[_|Ne];[reflexivity|contradiction].
+ intros k In;rewrite Dfin;exact(Doms k In).
Qed.

 
Theorem crossing_pair_linked {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit root heap:word 64) size stride cap value ret live tag:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->
heap_ptr_at s heap ->sourceBase<=w2n heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->aligned 3 nodes ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->
live n ->(p=n2w 0 \/live p) ->w2n bit<w2n(n2w size*n2w 8:word 64) ->leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns os hp,grown_arrays t tab heap ns os hp cap stride /\
linked_nodes t ns(n2w size*n2w 8)%w(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\
node_header t tab(n2w 0)(next+n2w 1+n2w 1)%w(2*cap)stride /\apart_insertion_layout t tab heap ns os(pos+n2w 1)%w size stride(2*cap) /\
(leaf_table_slot t tab 56 root \/leaf_table_slot t tab 56(next+n2w 1)%w) /\memaddrs t=memaddrs s.
Proof.
intros Lay Head KN Nx Cap1 Ps Small Hp Base Lim Hi An Place Fit Large Live O Ln Lp Bb Root M T Bit V N P Run.
pose proof Lay as(Dist & KH & _ & Width & _ & Rk & _ & _ & _ & Ns & _).
pose proof Dist as(Rt & Rn & Ro & NH & OH & NO).
assert(Sep:nodes_separate tab nodes cap)by(unfold nodes_separate;unfold segment_apart in NH;lia).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply offset_equal in E;[contradiction|change(dimword 64) with 18446744073709551616;lia..]. }
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Bits:w2n bit<=w2n(n2w size*n2w 8:word 64))by lia.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:w2n next<=cap)by lia.
assert(LiveB:forall i,live i ->w2n i<=cap /\i<>next)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
pose proof(leaf_linked entry z tab next size stride keys nodes ord pos cap value id _ live tag M eq_refl eq_refl Head B Ps Lay KN LiveB O Call) as Lz.
destruct(in_capacity_apart_leaf_layout entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(V24 & _ & -> & Gz & Next & Layout).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dz.
destruct(distinct_leaf_addresses tab nodes ord cap next pos Dist B ltac:(lia))as(Hd & Ho & _).
assert(R56:leaf_table_slot z tab 56 root).
{ split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dz;exact(proj1 Root)|].
unfold gas_cell;rewrite(apart_unused_leaf entry z tab next size stride keys nodes ord pos cap value(ValWord next) M eq_refl eq_refl Head B Ps Lay Call);[exact(proj2 Root)| | | | |].
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
rewrite frame_slot_offset by lia;unfold segment_apart in KH;destruct KH as[KH|KH];[left;lia|right;nia].
- intros(off & In & Eq);refine(Hd 56(n2w off)ltac:(lia) _ Eq);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(off<18446744073709551616);cbn in In;lia].
- exact(Ho 56 ltac:(lia)).
- exact(Off 56 24 ltac:(lia) ltac:(lia) ltac:(lia)).
- exact(Off 56 64 ltac:(lia) ltac:(lia) ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs2 & pc2 & ls2 & sh2 & id2 & z2 & fin2 & Args2 & Look2 & Call2 & Tail2 & ->).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")bit)by(apply bind_other;[discriminate|exact Bit]).
cbn [extra.OPT_MMAP eval] in Args2;rewrite Tp,Dp in Args2;injection Args2 as <-.
assert(Fn2:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
assert(Cp:code pre=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
unfold lookup_code in Look2;rewrite Cp,Fn2 in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(entry2:=st) in * end.
pose proof Layout as(_ & _ & _ & _ & _ & _ & L0z & L8z & L32z & Nsz & L24z & L48z).
assert(M2:mapped entry2)by exact(mapped_preserved _ entry _ _ Call M).
assert(Hp2:heap_ptr_at entry2 heap)by(unfold heap_ptr_at;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp).
assert(Bd:forall i,live i ->w2n i<=cap)by(intros i L;destruct(Live i L);lia).
assert(Gr:cap<w2n(next+n2w 1)%w)by lia.
destruct(new_internal_grow_copy entry2 z2 tab heap nodes(next+n2w 1)%w bit cap stride id2(n2w size*n2w 8)%w live tag M2 eq_refl eq_refl Next Nsz Hp2 Base Lim Hi Rt
Gr ltac:(lia) Small An NH Place Fit Large Bd Lz Call2)as(-> & Hz2 & Dz2 & Kz2 & ns & os & hp & Arr & Lns & Vni & Dni).
assert(Lone:linked_nodes z nodes(n2w size*n2w 8)%w(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)).
{ intros i ->;split;[exact V24|split;[lia|intros Ne;contradiction]]. }
destruct(new_internal_grow_copy entry2 z2 tab heap nodes(next+n2w 1)%w bit cap stride(ValWord(next+n2w 1)%w)(n2w size*n2w 8)%w(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)
M2 eq_refl eq_refl Next Nsz Hp2 Base Lim Hi Rt Gr ltac:(lia) Small An NH Place Fit Large ltac:(intros i ->;lia) Lone Call2)as(_ & _ & _ & _ & ns' & os' & hp' & Arr' & Lnl & _ & _).
assert(Ens:ns'=ns)by(pose proof(proj1(proj2 Arr))as X;pose proof(proj1(proj2 Arr'))as Y;rewrite X in Y;injection Y as ->;reflexivity).
subst ns'.
assert(Vnl:valid_field z2 ns next 24(n2w size*n2w 8)%w)by exact(proj1(Lnl next eq_refl)).
pose proof Arr as(A32 & A40 & A48 & B1 & B2 & B3 & B4 & Al1 & Al2 & Al3 & Hpz).
pose proof(proj1(evaluate_invariants _ _ _ _ Call2)) as Dz2'.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Tp2:has_word pre2(strlit "t")tab)by(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ns3:leaf_table_slot pre2 tab 40 ns).
{ split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2;change(memaddrs entry2(tab+n2w 40)%w);exact(proj1 Nsz)|exact A40]. }
assert(Sep2:nodes_separate tab ns(2*cap))by(unfold nodes_separate;pose proof(w2n_lt heap_limit);lia).
assert(Bn:w2n n<=cap)by(destruct(Live n Ln);lia).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|destruct(Live p L);lia]).
assert(NiNl:(next+n2w 1)%w<>next)by(intro E;apply(f_equal w2n)in E;lia).
assert(NiN:(next+n2w 1)%w<>n)by(intro E;destruct(Live n Ln);apply(f_equal w2n)in E;lia).
assert(NlN:next<>n)by(intro E;destruct(Live n Ln);subst;lia).
assert(NiP:(next+n2w 1)%w<>p)by(intro E;destruct Lp as[->|L];apply(f_equal w2n)in E;[change(w2n(n2w 0:word 64))with 0 in E;lia|destruct(Live p L);lia]).
assert(FNi:~live(next+n2w 1)%w)by(intro L;destruct(Live _ L);lia).
assert(FNl:~live next)by(intro L;destruct(Live _ L);lia).
assert(LzP:linked_nodes pre2 ns(n2w size*n2w 8)%w live tag)by exact Lns.
assert(VniP:valid_field pre2 ns(next+n2w 1)%w 24 bit)by exact Vni.
assert(VnlP:valid_field pre2 ns next 24(n2w size*n2w 8)%w)by exact Vnl.
pose proof(relink_linked pre2 fin2 tab ns(2*cap)(next+n2w 1)%w next n p bit(n2w size*n2w 8)%w live tag ret Sep2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
NiNl NiN NlN NiP FNi FNl Ln(fun i L=>ltac:(pose proof(Bd i L);lia)) ltac:(intro E;rewrite E in Bb;lia) Bits LzP VniP VnlP(Dni 8 ltac:(cbn;auto))(Dni 16 ltac:(cbn;auto))
Tp2(header_read_at _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(bind_same _ _ _)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P) Tail2)as Lfin.
destruct(relink_header pre2 fin2 tab ns(2*cap)(next+n2w 1)%w next n p ret Sep2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Tp2(header_read_at _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(bind_same _ _ _)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P) Tail2)as(Dfin & Hkeep & R56').
assert(Cz2:code pre2=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call2)Cp).
pose proof(globals_check_sound _ copy_globals_env insertion_relink eq_refl pre2 fin2 _ Cz2 Tail2) as Gfin.
assert(Dall:memaddrs fin2=memaddrs s)by(rewrite Dfin;change(memaddrs z2=memaddrs s);rewrite Dz2;exact Dz).
assert(Dz2s:memaddrs z2=memaddrs z)by(rewrite Dz2;reflexivity).
assert(HK:forall off,off<88 ->off<>56 ->memory fin2(tab+n2w off)%w=memory z2(tab+n2w off)%w)by(intros off O1 O2;exact(Hkeep off O1 O2)).
change(exists ns0 os0 hp0,grown_arrays fin2 tab heap ns0 os0 hp0 cap stride /\
linked_nodes fin2 ns0(n2w size*n2w 8)%w(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\
node_header fin2 tab(n2w 0)(next+n2w 1+n2w 1)%w(2*cap)stride /\apart_insertion_layout fin2 tab heap ns0 os0(pos+n2w 1)%w size stride(2*cap) /\
(leaf_table_slot fin2 tab 56 root \/leaf_table_slot fin2 tab 56(next+n2w 1)%w) /\memaddrs fin2=memaddrs s).
exists ns,os,hp;split;[|split;[exact Lfin|split;[|split;[|split;[|exact Dall]]]]].
- refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _))))))))));
[rewrite HK by lia;exact A32|rewrite HK by lia;exact A40|rewrite HK by lia;exact A48|unfold heap_ptr_at;rewrite Gfin;exact Hpz].
- apply(header_transfer z2 fin2);[exact Dfin|intros off In;apply HK;cbn in In;lia|exact Hz2].
- pose proof Lay as(_ & _ & Pos0 & Wd & Sz & _).
assert(Slot:forall off w,off<88 ->off<>56 ->leaf_table_slot z2 tab off w ->leaf_table_slot fin2 tab off w).
{ intros off w O1 O2(Dm & Vm);split;[rewrite Dfin;exact Dm|unfold gas_cell;rewrite HK by lia;exact Vm]. }
assert(SlotZ:forall off w,List.In off[0;24] ->leaf_table_slot z tab off w ->leaf_table_slot z2 tab off w).
{ intros off w In(Dm & Vm);split;[rewrite Dz2s;exact Dm|unfold gas_cell;change(memory z2(tab+n2w off)%w=panSem.Word w);rewrite(Kz2 off ltac:(cbn in In|-*;tauto));exact Vm]. }
refine(conj _(conj _(conj Pos0(conj Wd(conj Sz(conj _(conj _(conj _(conj _(conj _(conj _ _))))))))))).
+ unfold distinct_leaf_arrays,segment_apart;pose proof(w2n_lt heap_limit);lia.
+ unfold segment_apart;lia.
+ pose proof(w2n_lt heap_limit);lia.
+ apply Slot;[lia|lia|exact(SlotZ 0 _ ltac:(cbn;auto) L0z)].
+ apply Slot;[lia|lia|exact(Hz2 8 _ (or_intror(or_intror(or_intror eq_refl))))].
+ apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 32)%w);rewrite Dz2s;exact(proj1 L32z)|exact A32]].
+ apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2s;exact(proj1 Nsz)|exact A40]].
+ apply Slot;[lia|lia|exact(SlotZ 24 _ ltac:(cbn;auto) L24z)].
+ apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 48)%w);rewrite Dz2s;exact(proj1 L48z)|exact A48]].
- assert(R56z2:leaf_table_slot z2 tab 56 root).
{ split;[change(memaddrs z2(tab+n2w 56)%w);rewrite Dz2s;exact(proj1 R56)|unfold gas_cell;change(memory z2(tab+n2w 56)%w=panSem.Word root);rewrite(Kz2 56 ltac:(cbn;tauto));exact(proj2 R56)]. }
destruct R56' as[E|E];[left|right];(split;[change(memaddrs fin2(tab+n2w 56)%w);rewrite Dfin;exact(proj1 R56z2)|unfold gas_cell]).
+ change(memory fin2(tab+n2w 56)%w=panSem.Word root);rewrite E;exact(proj2 R56z2).
+ change(memory fin2(tab+n2w 56)%w=panSem.Word(next+n2w 1)%w);exact E.
Qed.

Lemma comparison_post_cross {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap:word 64) live tag size stride cap value ret:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->
heap_ptr_at s heap ->sourceBase<=w2n heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->aligned 3 nodes ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->
leaf_table_slot s tab 56 root ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord ka) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->has_word s(strlit "leaf")leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
(linked_post t tab keys nodes ord pos next root size stride cap live tag \/
exists bit root' ns os hp,w2n bit<size*8 /\(root'=root \/root'=(next+n2w 1)%w) /\grown_arrays t tab heap ns os hp cap stride /\
linked_post t tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride(2*cap)
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Hp Base Lim Hi An Place Fit Large Live O Lr Rs Ll Tl M T K A Len Width L V Run.
pose proof Lay as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof Dist as(Rt & Rn & _ & NH & _).
assert(Sep:nodes_separate tab nodes cap)by(unfold nodes_separate;unfold segment_apart in NH;lia).
assert(Bound:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
destruct(compared_access_path s t ka b size ret M K A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Dsm & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(update_linked pre fin tab nodes leaf cap value ret _ live tag Sep Bound Ll Tl(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
ltac:(apply bind_other;[discriminate|exact L]) ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) O Up)
as(Lf & Df & Hf).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(state_frame t)=memaddrs s);rewrite Frame;exact Df).
split;[exact Dt|left].
change(linked_post(state_frame t)tab keys nodes ord pos next root size stride cap live tag);rewrite Frame.
split;[exact Lf|split;[|split]].
+ apply(header_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Head].
+ apply(layout_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Lay].
+ split;[change(memaddrs fin(tab+n2w 56)%w);rewrite Df;exact(proj1 Rs)|unfold gas_cell;change(memory fin(tab+n2w 56)%w=panSem.Word root);rewrite Hf by lia;exact(proj2 Rs)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(insertion_setup_linked pre fin insertion_allocations nodes root(n2w size*n2w 8)%w live tag d ret O Lr
ltac:(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) ltac:(rewrite Bits;lia)
(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) New)
as(u & fin2 & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Tu:has_word u(strlit "t")tab)by(unfold has_word;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:has_word u(strlit "d")d)by(unfold has_word;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Hpu:heap_ptr_at u heap)by(unfold heap_ptr_at;change(FLOOKUP(globals(state_frame u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
destruct(crossing_pair_linked u fin2 tab keys nodes ord pos next i p d root heap size stride cap value ret live tag
ltac:(change(apart_insertion_layout(state_frame u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)
ltac:(change(node_header(state_frame u)tab(n2w 0)next cap stride);rewrite Fr;exact Head) KN
Nx Cap1 Ps Small Hpu Base Lim Hi An Place Fit Large Live ltac:(change(linked_nodes(state_frame u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)
Li Lp ltac:(rewrite Bits;lia) ltac:(change(leaf_table_slot(state_frame u)tab 56 root);rewrite Fr;exact Rs)
Mu Tu Du Vu I P Tail)as(ns & os & hp & Arr & Lf & Hf & Yf & Rf & Df).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(state_frame t)=memaddrs s);rewrite Frame,<-End;change(memaddrs fin2=memaddrs s);rewrite Df;change(memaddrs(state_frame u)=memaddrs(state_frame s));rewrite Fr;reflexivity).
split;[exact Dt|right].
assert(ArrT:grown_arrays t tab heap ns os hp cap stride)
by(change(grown_arrays(state_frame t)tab heap ns os hp cap stride);rewrite Frame,<-End;exact Arr).
destruct Rf as[Rf|Rf];[exists d,root,ns,os,hp|exists d,(next+n2w 1)%w,ns,os,hp];(split;[exact Dsm|split;[auto|split;[exact ArrT|]]]).
+ change(linked_post(state_frame t)tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root size stride(2*cap)
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;
exact(conj Lf(conj Hf(conj Yf Rf))).
+ change(linked_post(state_frame t)tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w(next+n2w 1)%w size stride(2*cap)
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;
exact(conj Lf(conj Hf(conj Yf Rf))).
Qed.

Theorem populated_set_post_cross {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap:word 64) live tag size stride cap value ret:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
heap_ptr_at s heap ->sourceBase<=w2n heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->aligned 3 nodes ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->
leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
(linked_post t tab keys nodes ord pos next root size stride cap live tag \/
exists bit root' ns os hp,w2n bit<size*8 /\(root'=root \/root'=(next+n2w 1)%w) /\grown_arrays t tab heap ns os hp cap stride /\
linked_post t tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride(2*cap)
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Width Hp Base Lim Hi An Place Fit Large Live O Lr Rs M T K V Run.
assert(B:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i Li E;destruct(Live i Li);subst;change(w2n(n2w 0:word 64))with 0 in *;lia).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_linked_result entry z tab (n2w size) nodes root live tag val eq_refl Len Ns Rs O Lr Call) as (leaf & -> & Valid & Tag).
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(Lf:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in End;cbn [evaluate_body zero_leaf_guard eval] in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(set_comparison,st0)=(Some(panSem.Return ret),last)) in End.

assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(state_frame st0));rewrite F0;exact M).
assert(Tg:tag leaf=(n2w size*n2w 8)%w)by(destruct Tag as[E|E];[exfalso;exact(NZ leaf Valid E)|exact E]).
assert(Ds0:memaddrs st0=memaddrs s)by(change(memaddrs(state_frame st0)=memaddrs(state_frame s));rewrite F0;reflexivity).
assert(Hp0:heap_ptr_at st0 heap)by(unfold heap_ptr_at;change(FLOOKUP(globals(state_frame st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
destruct(comparison_post_cross st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap live tag size stride cap value ret
ltac:(change(apart_insertion_layout(state_frame st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head) KN
ltac:(intros j k Bj In;rewrite Ds0;exact(Mapped j k Bj In)) Nx Cap1 Ps Small Bsz Hp0 Base Lim Hi An Place Fit Large Live
ltac:(change(linked_nodes(state_frame st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O) Lr
ltac:(change(leaf_table_slot(state_frame st0)tab 56 root);rewrite F0;exact Rs) Valid Tg Mst
ltac:(unfold st0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl)
ltac:(unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K) Adr
ltac:(unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) Width Lf
ltac:(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V) End)as(Dl & Post).
split;[change(memaddrs last=memaddrs s);rewrite Dl;exact Ds0|exact Post].
Qed.
End QQj.

Module Que.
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
Import alignment.

Import Qc6.
Import QTR QUx QhP Qba.
Import Qad Q4Z Qae QgE Qi6 QUs Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qs6 Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu QQ Q2s QfT QdA.
Import Parameters SourceSemantics.
Import Qkb Qjp Q5c QjT QcV QaZ Q5S.

Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.

Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.

 
Definition table_capacity (cap:N):Prop:=exists k,cap=4*2^k.
Lemma capacity_even cap:table_capacity cap ->N.Even cap.
Proof. intros(k & ->);exists(2*2^k);lia. Qed.
Coercion capacity_even:table_capacity>->N.Even.
Lemma capacity_next cap:table_capacity cap ->table_capacity(2*cap).
Proof. intros(k & ->);exists(k+1);rewrite N.pow_add_r;change(2^1)with 2;lia. Qed.
Lemma capacity_first:table_capacity 4.
Proof. exists 0;reflexivity. Qed.

 
Definition deletion_ready {F}(s:state 64 F)(tab okeys onodes oord:word 64) ocap size stride:=
exists keys nodes ord pos next root tag cap,
linked_post s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag /\
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) /\
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) /\
((w2n next=1 /\root=n2w 0 /\w2n pos=0) \/(0<w2n root<w2n next /\w2n next=2*w2n pos)) /\
w2n next<=cap /\table_capacity cap /\2<=cap /\cap<134217728 /\stride<1048576 /\size*8<dimword 64 /\(size=20 \/size=52) /\
aligned 3 nodes /\w2n heap_limit<=w2n tab /\allocated_through sourceBase(globals s) /\
((keys=okeys /\nodes=onodes /\ord=oord /\cap=ocap /\w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/
(sourceBase<=w2n keys /\w2n keys+(cap+1)*stride<=w2n nodes /\w2n nodes+(cap+1)*32<=w2n ord /\allocated_through(w2n ord+(cap+1)*8)(globals s))).

Lemma fits_of_bounds cap stride:cap<134217728 ->stride<1048576 ->growth_fits cap stride /\allocated_growth_fits cap stride.
Proof.
intros C S;split;intros w[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia.
Qed.

Lemma range_inserted(live:word 64->Prop)(next:word 64) i:0<w2n next ->w2n next+2<dimword 64 ->(forall j,live j <->0<w2n j<w2n next) ->
inserted_live live(next+n2w 1)%w next i <->0<w2n i<w2n next+2.
Proof.
intros Z B L;unfold inserted_live;rewrite L.
assert(N1:w2n(next+n2w 1)%w=w2n next+1)by(apply plus_one_word with(n:=dimword 64);lia).
split;[intros[H|[->| ->]];lia|intros H].
destruct(N.lt_ge_cases(w2n i)(w2n next))as[Lt|Ge];[left;lia|right].
destruct(N.eq_dec(w2n i)(w2n next))as[E|Ne];[right;exact(word_eq_w2n _ _ E)|left;apply word_eq_w2n;lia].
Qed.

 
Theorem deletion_step {F}(s t:state 64 F)(tab okeys onodes oord b:word 64) ocap size stride value ret:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
deletion_ready t tab okeys onodes oord ocap size stride /\memaddrs t=memaddrs s.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M T K V Run.
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Run':=Run).
pose proof(table_run_floor s t(function_body guestFn_htab_set)_ sourceBase ltac:(vm_compute;reflexivity) M Floor Run(or_intror(ex_intro _ _ eq_refl))) as Floor'.
assert(PlaceT:(keys=okeys /\nodes=onodes /\ord=oord /\cap=ocap /\w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/
(sourceBase<=w2n keys /\w2n keys+(cap+1)*stride<=w2n nodes /\w2n nodes+(cap+1)*32<=w2n ord /\allocated_through(w2n ord+(cap+1)*8)(globals t))).
{ destruct Place as[Orig|(Sk & KE & NO & Ford)];[left;exact Orig|right;split;[exact Sk|split;[exact KE|split;[exact NO|]]]].
exact(table_run_floor s t(function_body guestFn_htab_set)_ _ ltac:(vm_compute;reflexivity) M Ford Run(or_intror(ex_intro _ _ eq_refl))). }
assert(Mt:mapped t)by exact(mapped_preserved _ _ _ _ Run M).
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(linked_set_step s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)
as(Dt & (pos' & next' & root' & tag' & Post' & KN' & Mapped' & Shape' & Nc' & Ev' & _ & _ & _)).
split;[|exact Dt].
exists keys,nodes,ord,pos',next',root',tag',cap.
repeat(split;[eassumption|]);exact PlaceT.
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1 & _ & _)|(Rr & Np)];[lia|].
destruct Post as(O & Head & Lay & Rs).
destruct Floor as(hp & Hpg & Lo & Up).
assert(PlaceX:(w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as <-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(populated_set_post_cross s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia) ltac:(lia) Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L) O Rr Rs M T K V Run)
as(Dt & [Same|(bit & root' & ns & os & hp' & Bb & Rr' & Arr & Post')]);split;try exact Dt.
+ exists keys,nodes,ord,pos,next,root,tag,cap.
split;[exact Same|split;[exact KN|split;[intros i k Bi In;rewrite Dt;exact(Mapped i k Bi In)|split;[right;exact(conj Rr Np)|]]]].
repeat(split;[eassumption|]);exact PlaceT.
+ pose proof Arr as(A32 & A40 & A48 & B1 & B2 & B3 & B4 & Al1 & Al2 & Al3 & Hpz).
assert(Lim:w2n heap_limit=2952790016)by exact limit_val.
assert(N2:w2n(next+n2w 1+n2w 1)%w=w2n next+2)by(rewrite plus_one_word with(n:=dimword 64);try rewrite plus_one_word with(n:=dimword 64);lia).
assert(Px:w2n(pos+n2w 1)%w=w2n pos+1)by(apply plus_one_word with(n:=dimword 64);lia).
exists hp,ns,os,(pos+n2w 1)%w,(next+n2w 1+n2w 1)%w,root',(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w),(2*cap).
destruct Post' as(O' & H' & L' & R').
split;[split;[|exact(conj H'(conj L' R'))]|].
{ apply(linked_iff t ns _(inserted_live(fun i=>0<w2n i<w2n next)(next+n2w 1)%w next)_(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w));[|reflexivity|exact O'].
intros i;rewrite N2;symmetry;apply range_inserted;[lia|lia|reflexivity]. }
split;[unfold segment_apart;lia|].
split;[intros i k Bi In;rewrite(proj2 Mt);apply(heap_node_field_domain ns i(2*cap)k);[lia|lia|exact Al1|exact Bi|exact In]|].
split;[right;split;[destruct Rr' as[-> | ->];[lia|rewrite plus_one_word with(n:=dimword 64);lia]|lia]|].
split;[lia|split;[exact(capacity_next cap Ev)|split;[lia|split;[lia|split;[exact Sb|split;[exact Bsz|split;[exact Width|split;[exact Al1|split;[exact Hi|split;[exact Floor'|]]]]]]]]]].
right;split;[lia|split;[lia|split;[lia|exists hp';split;[exact Hpz|lia]]]].
Qed.

 
Theorem deletion_step_keep {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64) ocap size stride value ret:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n heap_limit<=w2n a ->table_apart a tab okeys onodes oord stride ocap ->memory t a=memory s a.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M T K V Run High Apart.
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
destruct Post as(O & Head & Lay & Rs).
pose proof Lay as(Dist & KH & Pos0 & Wd & Sz & Rk & _).
pose proof Dist as(Rt & Rn & Ro & _).
assert(Room:table_room tab keys nodes ord stride cap)by(unfold table_room;lia).
destruct Floor as(hp & Hpg & Lo & Up).
assert(Ap:table_apart a tab keys nodes ord stride cap).
{ destruct Place as[(-> & -> & -> & -> & _)|(_ & KE & NO & (hp2 & Hpg2 & L2 & U2))];[exact Apart|].
rewrite Hpg in Hpg2;injection Hpg2 as <-.
destruct Apart as(St & _);unfold table_apart,seg_apart;split;[exact St|lia]. }
destruct Shape as[(N1 & -> & P0)|(Rr & Np)].
- assert(Empty:root_known_empty s tab)by exact(proj2 Rs).
pose proof(empty_setter_apart s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia) ltac:(lia) Lay Run) as W.
apply W;destruct Ap as(St & Sk & Sn & So);destruct Room as(R1 & R2 & R3 & R4).
intros[Key|[Int|[Ord|(i & In & E)]]].
+ unfold seg_apart in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+ exact(internal_cells_apart a nodes next cap ltac:(lia) R3 Sn Int).
+ exact(order_slot_apart a ord pos cap ltac:(lia) R4 So Ord).
+ cbn in In;subst a;apply(header_word_apart _ tab i ltac:(lia) R1 St);reflexivity.
- apply(populated_set_above_linked s t tab keys nodes ord pos next root b hp a(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Room Ap Lay Head Nc ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Bsz Width Hpg Up Hi Fit Large High O Rr
ltac:(intros i L;cbv beta in L;lia) ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia) Rs M T K V Run).
Qed.

Definition deletion_union_state {F}(start:state 64 F) tab okeys onodes oord ocap size stride(u:state 64 F):=
deletion_ready u tab okeys onodes oord ocap size stride /\memaddrs u=memaddrs start /\
forall a,w2n heap_limit<=w2n a ->table_apart a tab okeys onodes oord stride ocap ->memory u a=memory start a.

 
Theorem deletion_union {F}(start t:state 64 F)(tab okeys onodes oord:word 64) ocap size stride rv:
mapped start ->has_word start(strlit "dst")tab ->deletion_ready start tab okeys onodes oord ocap size stride ->
evaluate(function_body guestFn_htab_union_into,start)=(Some(panSem.Return rv),t) ->
deletion_union_state start tab okeys onodes oord ocap size stride t.
Proof.
intros M Dst Ready Run.
change(deletion_union_state start tab okeys onodes oord ocap size stride(state_frame t)).
refine(union_iteration_return start(deletion_union_state start tab okeys onodes oord ocap size stride)(proj1 M)_ t rv Run _).
- intros entry finish v At Set_ (R & D & Keep).
destruct(union_setter_arguments start entry tab(proj1 M) Dst At)as(caller & key & val & _ & T & K & V & _ & _).
assert(Me:mapped entry)by exact(path_mapped _ _ _ _ M At).
assert(Re:deletion_ready entry tab okeys onodes oord ocap size stride)by exact R.
destruct(deletion_step entry finish tab okeys onodes oord key ocap size stride(Word val)v Re Me T K V Set_)as(R' & D').
split;[exact R'|split;[change(memaddrs finish=memaddrs start);rewrite D';exact D|]].
intros a High Ap;change(memory finish a=memory start a).
rewrite(deletion_step_keep entry finish tab okeys onodes oord key a ocap size stride(Word val)v Re Me T K V Set_ High Ap);exact(Keep a High Ap).
- split;[exact Ready|split;[reflexivity|intros;reflexivity]].
Qed.

Lemma scratch_word_domain(base:word 64) off:aligned 3 base=true ->off mod 8=0 ->scratchStart<=w2n base ->w2n base+off+8<=scratchEnd ->
scratchEnd<=dimword 64 ->ordinaryDomain(base+n2w off)%w.
Proof.
intros Al O Lo Hi D.
apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
assert(W:w2n(base+n2w off)%w=w2n base+off)by(apply frame_slot_offset;lia).
apply scratch_in_ordinaryDomain;rewrite W;[rewrite N.Div0.add_mod,Al,O;reflexivity|lia].
Qed.

 
Theorem fresh_deletion_ready {F}(s:state 64 F)(tab keys nodes ord parent:word 64):
mapped s ->scratch_table_order tab keys nodes ord parent 24 4 ->
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell s tab i=panSem.Word w) ->
aligned 3 tab=true ->aligned 3 nodes=true ->w2n parent<=scratchEnd ->allocated_through sourceBase(globals s) ->
deletion_ready s tab keys nodes ord 4 20 24.
Proof.
intros M Ord H At An Pe Floor.
pose proof Ord as(Lo & ON & NK & KT & TP).
destruct(reverse_array_separation tab keys nodes ord parent 24 4 Ord)as(Dist & KH).
assert(SE:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(SS:w2n heap_limit=scratchStart)by(rewrite limit_val,scratch_val;reflexivity).
assert(HD:forall off,off<88 ->off mod 8=0 ->memaddrs s(tab+n2w off)%w).
{ intros off O8 Om;rewrite(proj2 M);apply scratch_word_domain;[exact At|exact Om|lia|lia|exact SE]. }
assert(Slot:forall off w,off<88 ->off mod 8=0 ->List.In(off,w)(deletion_header_words keys nodes ord) ->leaf_table_slot s tab off w).
{ intros off w O8 Om In;split;[exact(HD off O8 Om)|exact(H off w In)]. }
exists keys,nodes,ord,(n2w 0),(n2w 1),(n2w 0),(fun _=>n2w 0),4.
split;[split;[|split;[|split]]|].
- intros i L;cbv beta in L;change(w2n(n2w 1:word 64))with 1 in L;lia.
- intros off w Cases;destruct Cases as[E|[E|[E|E]]];injection E as -> ->;
(split;[apply HD;reflexivity|apply H;cbn;tauto]).
- refine(conj Dist(conj KH(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))))))));
try(apply Slot;[lia|reflexivity|cbn;tauto]);try lia;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt parent);lia.
- apply Slot;[lia|reflexivity|cbn;tauto].
- split;[unfold segment_apart;lia|].
split;[intros i k Bi In;rewrite(proj2 M);assert(Kb:k<32)by(cbn in In;lia);
assert(Fw:w2n(node_field_word nodes i(n2w k))=w2n nodes+w2n i*32+k)
by(rewrite(bounded_node_field nodes i(n2w k)4);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);cbn in In;lia]|pose proof(w2n_lt parent);lia|exact Bi|rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]]);
apply scratch_in_ordinaryDomain;rewrite Fw;[|lia];
apply aligned_iff in An;change(w2n nodes mod 8=0)in An;
assert(K8:k mod 8=0)by(cbn in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity);
rewrite N.Div0.add_mod,(N.Div0.add_mod(w2n nodes)),An,K8,N.add_0_l;replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity|].
split;[left;split;[reflexivity|split;[reflexivity|reflexivity]]|].
split;[change(w2n(n2w 1:word 64))with 1;lia|split;[exact capacity_first|split;[lia|split;[lia|split;[lia|split;[change(dimword 64)with 18446744073709551616;lia|split;[left;reflexivity|split;[exact An|split;[lia|split;[exact Floor|]]]]]]]]]].
left;repeat split;try reflexivity;[lia|pose proof(w2n_lt parent);lia].
Qed.

 



 



 
End Que.

Module Q5Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qjn Qee QbM Qff QaF QaN.
Import Qaj QeK Qiu Qa4 QiA QiG Qeg QY QZ.
Import Qwz QBf Qgc Qg1.
Import Q1u Qmy Qef QdP Qaq Qa8.
Import QLN QMr QKc Qdh Qi5 QapY Qam QdZ QbG7 QZW.
Lemma valid_return_buffer_frame {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
(forall i,List.In i [144;216] ->gas_cell t ev i=gas_cell s ev i) ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros[Z|(hp & old & fresh & warm & dst & cap & Layout & Dst & Cap & Size & Sep)] Keys Dom Byte Words Slots.
- left;rewrite Slots by(cbn;auto);exact Z.
- right;exists hp,old,fresh,warm,dst,cap;split;[|rewrite(Slots 144 ltac:(cbn;auto)),(Slots 216 ltac:(cbn;auto));tauto].
pose proof(proj1 Layout)as(H & Al & Lim & _).
apply(indexed_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout);try assumption.
+ unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact H.
+ lia.
+ apply Keys;cbn;auto.
+ apply Keys;cbn;auto.
+ intros a Live;apply Words;pose proof(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm (proj1 Layout) a Live);change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Theorem push_valid_return_buffer {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Stack Width Valid Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cells:forall addr,(w2n addr+8<=scratchStart \/ w2n ev<=w2n addr) ->away_stack_fields ev addr ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Side Away;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run addr);[destruct Side;[left|right];lia|apply Away;cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct Side as[L|H].
-- exact(returning_grown_push_heap s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run addr L).
-- exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) addr ltac:(lia) Away).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s). }
apply(valid_return_buffer_frame s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6) _ ((proj1(forallb_forall _ _))push_table_keys k In) s t _ (proj1 M) Run).
- intros addr Small;apply Cells;[auto|intros i I;apply scratch_frame_slot_disjoint;try exact Fr;destruct I as[<-|[<-|[<-|[]]]];lia].
- intros i I;apply Cells;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
+ right;destruct I as[<-|[<-|[]]];rewrite frame_slot_offset by lia;lia.
+ intros j J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by lia;lia.
Qed.

Import QsO QnI Qrh QZW Qwu QSk Qa1 Qmg Qct Qt9.
Lemma discard_push_valid {F}(s t:state 64 F)args ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->startup_stack s ev rec ->valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Valid Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
assert(Ven:valid_return_buffer en ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(valid_return_buffer_frame s en ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);intros;reflexivity. }
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
pose proof(push_valid_return_buffer en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body Logic.I)as Vz.
eapply(valid_return_buffer_frame z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
pose proof(push_valid_return_buffer en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body eq_refl)as Vz.
eapply(valid_return_buffer_frame z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
Qed.
Theorem message_result_valid_buffer {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) E Flow)as(u & SetData & Push).
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu & Vu).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
split.
- apply(indexed_stack_phrase_flow (message_result_push p) u t ev rec 1 r _ _ _ _ _ _ _ _ _ _ _ _ (message_result_push_check _ Q) Mu Fr Iu Push).
destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity].
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
eapply(discard_push_valid u t _ ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Mu Fr (proj1 Iu) Vu);eassumption.
Qed.
End Q5Z.

Module QQP.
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
Import Qw0 QjD QlD QbK Qno QJ Qau.
Import QcX.
Import Qac.
Import QIO QJu Qct QdP QtC QjA QaK QbM QeH.
Import QE1 QOQ QvO Q3I QND Qmz QjH Qi2 Qbf Qfm Qaa Qaf.
Import Qrh QgU Qea Qcu Qel QdZ QbC QaB Qba Qmg QyL.
Import QLM QZ.
Import QOw Qt9 QsO QnI Qab Ql5.
Import Qb5 QJf QaW Qbo Qah Qnz QY QZW.
Import Qwu Q5Z QLN QEY Q4u.
Definition retdata_slot_check (offsets:list N):=forallb(fun i=>(i<?280) && negb(i=?144) && negb(i=?216))offsets.
Lemma valid_slot_frame {F}(s t:state 64 F) p r ev names offsets bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
forallb(bound_slot_routine(member_name names)offsets)names=true ->forallb(preserves_key(strlit "ev")4)names=true ->
bound_frame_writes(member_name names)offsets p=true ->checked_writes p=true ->retdata_slot_check offsets=true ->
forallb(fun k=>call_global_check k (preserves_key k 6) p)table_global_keys=true ->
evaluate(p,s)=(r,t) ->valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (Low & Roof & _) Ev Valid Calls EvChecks Writes Check Off Keys Run.
change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Keep:forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a Dist;pose proof(bound_slots_separate _ _ _ _ _ _ (proj1 M) Ev (slot_globals_checked _ _ EvChecks)(bound_slot_calls_checked _ _ Calls) Writes Dist)as Sep.
exact(run_memory_cell p s a (proj1 M) Sep (p,s)(reached_root _ _) Check r t Run). }
assert(Allowed:forall i,List.In i offsets ->i<280 /\i<>144 /\i<>216).
{ intros i I;pose proof(proj1(forallb_forall _ _)Off i I)as B;repeat rewrite andb_true_iff in B;destruct B as((A & B) & C);
apply N.ltb_lt in A;apply Bool.negb_true_iff,N.eqb_neq in B,C;auto. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(valid_return_buffer_frame s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k I;exact(full_globals_sound k _ (preserves_key_sound k 6) p (proj1(forallb_forall _ _)Keys k I) s t r (proj1 M) Run).
- intros a L;apply Keep;intros i I Eq;specialize(Allowed i I);subst a;rewrite frame_slot_offset in L by lia;lia.
- intros i I;apply Keep;intros j J Eq;specialize(Allowed j J);apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !frame_slot_offset in Eq by lia;lia.
Qed.




Corollary accounting_valid_buffer {F}(s t:state 64 F)r ev bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(failed_accounting,s)=(r,t) ->valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev V Run;apply(valid_slot_frame s t failed_accounting r ev accounting_helpers accounting_slots _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev V);try exact Run;vm_compute;reflexivity.
Qed.
End QQP.

Module Q6e.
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
Import Qw0 QjD QlD QbK Qno QJ Qau.
Import QcX.
Import Qac.
Import QIO QJu Qct QdP QtC QjA QaK QbM QeH.
Import QE1 QOQ QvO Q3I QND Qmz QjH Qi2 Qbf Qfm Qaa Qaf.
Import Qrh QgU Qea Qcu Qel QdZ QbC QaB Qba Qmg QyL.
Import QLM QZ.
Import QOw Qt9 QsO QnI Qab Q4u Ql5.
Import Qb5 QJf QaW Qbo Qah Qnz QY QZW.
Import Q23 QbcH QaG QpE QFe.
Theorem empty_success_call_index {F}(s t:state 64 F) child ev rec logs tab bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->frame_record ev ->w2n child+280<=w2n ev ->
w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->
holds(empty_collection child 88 logs 8)(memory s) ->holds(empty_collection child 136 tab 24)(memory s) ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(incorporate_success_call,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch (FloorEv & Limit & _) Gap LogFit TabFit Logs Table
((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix) Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(empty_child_success_state en z ev child logs tab rv (proj1 M) Ev eq_refl ltac:(lia) Gap LogFit TabFit Logs Table Call)as(G & Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,outside_refund ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
assert(Cells:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;
destruct I as[<-|[<-|[<-|[]]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
split.
- split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+ intros;now rewrite Keys.
+ intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;
try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Lo by lia;lia.
Qed.
End Q6e.

Module QNO.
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
Import Qw0 QjD QlD QbK Qno QJ Qau.
Import QcX.
Import Qac.
Import QIO QJu Qct QdP QtC QjA QaK QbM QeH.
Import QE1 QOQ QvO Q3I QND Qmz QjH Qi2 Qbf Qfm Qaa Qaf.
Import Qrh QgU Qea Qcu Qel QdZ QbC QaB Qba Qmg QyL.
Import QZ.
Import QOw Qt9 QsO QnI Qab Ql5.
Import Qb5 QJf QaW Qbo Qah Qnz QY.
Import Q6e Qvx Qwu QZW QEY QaG QbcH QLM Q4u.
Definition unchanged_access_tables {F}(s:state 64 F) child:=
snapshot_covers(memory s)child 168 264 /\ snapshot_covers(memory s)child 176 272.
Definition empty_merge_collections {F}(s:state 64 F) (child parent:word 64):=
w2n child+280<=w2n parent /\ exists logs tab,w2n logs+24<=w2n child /\w2n tab+88<=w2n child /\
holds(empty_collection child 88 logs 8)(memory s) /\holds(empty_collection child 136 tab 24)(memory s).
End QNO.

Module Q6v.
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
Import Qw0 QjD QlD QbK Qno QJ Qau.
Import QcX.
Import Qac.
Import QIO QJu Qct QdP QtC QjA QaK QbM QeH.
Import QE1 QOQ QvO Q3I QND Qmz QjH Qi2 Qbf Qfm Qaa Qaf.
Import Qrh QgU Qea Qcu Qel QdZ QbC QaB Qba Qmg QyL.
Import QLM QZ.
Import QOw Qt9 QsO QnI Qab Q4u Ql5.
Import Qb5 QJf QaW Qbo Qah Qnz QY QZW.
Import Q23 QbcH QaG QpE QFe.
Import QQP QLN Q5Z Qvx QNO.
Lemma unchanged_rollback_valid {F}(s t:state 64 F) ev child bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->unchanged_access_tables s child ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(rollback_child_call,s)=(None,t) ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch (Ac & St) V Run;destruct(source_work_total statement_steps rollback_child_call s)as(k & W).
destruct(unchanged_child_rollback_call s t child k M Ch Ac St Run W)as(_ & Cells & Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(valid_return_buffer_frame s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);auto;intros;apply Cells.
Qed.
Lemma empty_success_valid {F}(s t:state 64 F) ev child bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "child")child ->empty_merge_collections s child ev ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(incorporate_success_call,s)=(None,t) ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (FloorEv & Limit & _) Ev Ch (Gap & logs & tab & LogFit & TabFit & Logs & Table) V Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(empty_child_success_state en z ev child logs tab rv (proj1 M) Ev eq_refl ltac:(lia) Gap LogFit TabFit Logs Table Call)as(G & Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,outside_refund ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(valid_return_buffer_frame s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);try assumption.
- intros;now rewrite Keys.
- intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Lo by lia;lia.
- intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Q6v.

Module QdhJ.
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
Import QKc Qdh QdG QaG Qar.
Import QMr QbG7 QZW Qci.
Import Qko QbLP QbQO QJ QaB Qdk QOw.
Import QLN QgD Qcq QOy Qabt QbLO Q0L.
Lemma returning_retdata_memory_fields {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Proof.
intros M Fr (Stack & Ix) Valid Run;pose proof Stack as(Ev & Cur & (empty & Empty) & Pl).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,buffer_offset i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i [->|[->| ->]];apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
assert(Away:forall i,buffer_offset i ->forall j,List.In j [144;152;216] ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros i [->|[->| ->]] j [<-|[<-|[<-|[]]]] E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
lazymatch goal with |- ?goal=>assert(Enough:(FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") /\(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i)) ->goal)end.
{ intros(Key & Fields);exact(conj Fields(buffer_fields_transfer s t ev Key Fields)). }
apply Enough;destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(Gl & Keep);split;[now rewrite Gl|intros i I;apply Keep;exact(Away i I)].
- destruct(gas_cell s ev 216)as[cap]eqn:Capacity.
pose proof(retdata_parent_read s ev 216 cap M Fr Ev ltac:(cbn;auto) Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+ destruct Ix as(((hp & old & fresh & warm & Ptr & Al & Hi & _) & _) & _).
destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(Keys & Span & _ & _ & _ & Keep).
split;[rewrite Keys,FLOOKUP_UPDATE;reflexivity|].
intros i I;apply Keep;[right;rewrite(Off i I);change(w2n heap_limit)with scratchStart in Span;lia|exact(Away i I)].
+ destruct(valid_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp & old & fresh & warm & dst & cap' & Layout & Dst & Cap' & Bound & _).
rewrite Capacity in Cap';injection Cap' as <-;pose proof(proj1 Layout)as(_ & _ & Hi & _);change(w2n hp<=scratchStart)in Hi.
destruct(source_work_total statement_steps message_set_retdata s)as(k & W).
destruct(reused_message_retdata s t ev dst cap len k (proj1 M) Ev Len Cap (retdata_parent_read s ev 144 dst M Fr Ev ltac:(cbn;auto) Dst) NZ Within Fit ltac:(pose proof(w2n_lt hp);lia) Run W)as(_ & Keys & _ & Keep).
split;[apply Keys|intros i I;apply Keep;[right;rewrite(Off i I);lia|apply(Away i I);cbn;auto]].
Qed.
End QdhJ.

Module QSv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qjn Qee QbM Qff QaF QaN.
Import Qaj QeK Qiu Qa4 QiA QiG Qeg QY QZ.
Import Qwz QBf Qgc Qg1.
Import Q1u Qmy Qef QdP Qaq Qa8.
Import Qag Qc7 Qbz Qel Qcq QiU QbE Qir.
Import QsO QnI Qrh QZW Qwu QSk Qa1 Qmg Qct Qt9.
Import QdZ QgD QdhJ Q5Z QLN.
Lemma push_memory_fields {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
assert(Off:forall i,buffer_offset i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;unfold buffer_offset in I;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,buffer_offset i ->away_stack_fields ev(ev+n2w i)%w).
{ intros i I j [<-|[<-|[<-|[]]]] E;unfold buffer_offset in I;apply offset_equal in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Key:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 6) (function_body guestFn_stack_push) _ s t _ (proj1 M) Run);vm_compute;reflexivity. }
enough(Fields:forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i)by exact(conj Fields(buffer_fields_transfer s t ev Key Fields)).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold gas_cell;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) _ ltac:(rewrite Off by exact I;lia) (Free i I)).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma discard_push_memory_fields {F}(s t:state 64 F)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(push_memory_fields en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(push_memory_fields en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Theorem message_result_memory_fields {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) E Flow)as(u & SetData & Push).
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu & Vu).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_retdata_memory_fields s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(SetFields & SetBuffer).
enough(Pushed:(forall i,buffer_offset i ->gas_cell t ev i=gas_cell u ev i) /\(placed_frame_buffer u ev ->placed_frame_buffer t ev)).
{ destruct Pushed as(Fields & Pl);split;[intros i Off;rewrite(Fields i Off);apply SetFields;exact Off|auto]. }
destruct Q as[->| ->];[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
eapply(discard_push_memory_fields u t _ ev rec r Mu Fr (proj1 Iu));eassumption.
Qed.
End QSv.

Module Qmi.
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
Import QD3 Qmz QDE Qoz QrH QpN Qct QaH.
Import Qb1 QbF QaK QbA QvD QYC Qea QgM QqB Qef.
Section ActiveDriver.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Definition active_warm_driver(s:state 64 F):Prop:=exists ev rec a b,
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Lemma active_warm_frame(s t:state 64 F):state_frame t=state_frame s ->active_warm_driver s ->active_warm_driver t.
Proof.
intros Eq(ev & rec & a & b & Fr & Lo & Gap & L);exists ev,rec,a,b;
exact(conj Fr(conj Lo(conj Gap(linked_frame_transfer s t ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq L)))).
Qed.
Lemma active_warm_rows(s:state 64 F)child:active_child s child ->active_warm_driver s ->nested_child_rows s child.
Proof.
intros Active(ev & rec & a & b & Fr & Lo & Gap & Stack & Tables & (hp & Rows) & Links).
pose proof(proj1 Stack)as E;unfold active_child in E,Active;rewrite Active in E;injection E as <-.
exists hp,a,b;split;[destruct Fr as(_ & Max & _);change(w2n child+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia|exact Rows].
Qed.
Definition warm_dispatch_case (s:state 64 F)(op:word 8):Prop:=linked_opcode_case s op \/opcode_effect_check stack_effect 3(w2w op)=true.


End ActiveDriver.
End Qmi.

Module Qar9.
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
Import Qmz Qoz QrH QpN Qct QaH.
Import Qku.
Import Qb1 Qyo Qnc QKt Qaj.
Import QCs QU7.
Import QVb Qae.
Import QOx.
Import Qmi QYC QgM QhW QD3 QDE Qef.
Section Combined.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first).
Definition warm_buffer_live (x:state 64 F):=W x /\active_buffered_frame x.
Lemma warm_buffer_frame (x y:state 64 F):state_frame y=state_frame x ->warm_buffer_live x ->warm_buffer_live y.
Proof.
intros E (A & B);exact(conj(active_warm_frame bs pl rows n bo arr tx log builder msg fence first x y E A)
(active_buffer_transfer x y E B)).
Qed.


End Combined.
End Qar9.

Module Qp9.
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
Import Qoz QpN Qct QaH.
Import Qku.
Import Qb1 Qyo Qnc QKt Qaj.
Import QCs QU7.
Import QVb Qae.
Import QOx.
Import Qmi QYC QgM QhW QD3 QDE Qef.
Import Qar9 QJu QIH QjA Qasu Qmz QrH.
Section Joint.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation WB := (@warm_buffer_live F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 F=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).
Definition joint_live (x:state 64 F):=Ix x /\WB x.
Lemma joint_frame (x y:state 64 F):state_frame y=state_frame x ->joint_live x ->joint_live y.
Proof.
intros E (I & B);split;[exact(indexed_handles_frame x y _ _ _ _ _ _ _ _ _ _ _ _ E I)|
exact(warm_buffer_frame bs pl rows n bo arr tx log builder msg fence first x y E B)].
Qed.


End Joint.
End Qp9.

Module Q83.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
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
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QAe QbU Qbe.
Import Qxr Qbn QbN.
Import Qeh.
Import QbE Qlz Qb2 QvA Qa2 Qaw QaH Qad QZ Q1Y.
Import Q5v Qh6 QPj Qvk Qbh Qam.
Import Qgh Qaq.
Lemma scratch_child_access_rows {F}(s:state 64 F)hp msg child other:
linked_access_group s hp msg other ->frame_record child ->w2n hp<=w2n heap_limit ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
exists a b,child_access_rows s hp child a b.
Proof.
intros G Fr Limit A B;destruct(linked_access_snapshot s hp msg child other G A B)as(a & b & Pa & Pb & Wa & Wb & Ra & Rb & Apart).
destruct Fr as(Low & _);change(w2n heap_limit<=w2n child)in Low.
exists a,b;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb(conj Apart(conj(older_instance_apart_child s hp a child(proj1 Ra)ltac:(lia))(older_instance_apart_child s hp b child(proj1 Rb)ltac:(lia)))))))))).
Qed.
End Q83.

Module QoK.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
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
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QAe QbU Qbe.
Import Qxr Qbn QbN.
Import Qeh.
Import QbE Qlz Qb2 QvA Qa2 Qaw QaH Qad QZ Q1Y.
Import Q5v Qh6 QPj Qvk Qbh Qam.
Import Qgh Qaq.
Import Q83 QbL Qc5 Qef Qku.
 
Definition warm_link_at {F}(s:state 64 F)msg off:=
exists hp r,gas_cell s msg off=Word(table_address r) /\truncate_row s hp r.
Lemma warm_link_instance {F}(s:state 64 F)msg off hp r:
warm_link_at s msg off ->gas_cell s msg off=Word(table_address r) ->
reusable_instance_ready s hp r ->linked_or_empty s r.
Proof.
intros(top & a & WordA & Ready & Linked) WordR R.
rewrite WordR in WordA;injection WordA as E.
rewrite(reusable_address_unique s hp top r a R Ready E);exact Linked.
Qed.
Lemma warm_links_root_memory {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
frame_record ev ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros Tables Fr Links A B.
pose proof Tables as(hp & old & fresh & warm & H & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & Unique & _).
assert(Access:linked_access_group s hp msg (old++fresh)).
{ unfold message_access_rows in W.
inversion W as[|a0 a l0 m0 R0 W1];subst;inversion W1 as[|a1 b l1 m1 R1 W2];subst;inversion W2;subst.
exists a,b;split;[exact W|split].
- apply(warm_link_instance s msg 152 hp a A (proj2(proj1 R0))).
apply(proj1(proj1 Group a ltac:(apply in_or_app;right;cbn;auto))).
- split.
+ apply(warm_link_instance s msg 160 hp b B (proj2(proj1 R1))).
apply(proj1(proj1 Group b ltac:(apply in_or_app;right;cbn;auto))).
+ eexists;exact(conj Group Unique). }
destruct(scratch_child_access_rows s hp msg ev _ Access Fr Limit (proj1 Links)(proj2 Links))as(a & b & Pair).
exists a,b;exact(conj Tables(conj (ex_intro _ hp Pair) Links)).
Qed.
End QoK.

Module QdhK.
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
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qsp Q2y.
Import Qg2 QJy Qg0 Qcg.
Import Qar Qbe Quz.
Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 Qke QJd Qto Qd4.
Import Qgn.
Import QD4.
Import Qhn QkB Qa2 QbU.
Import QhL QQb.
Import QaH QjA Qi5 Q21 QbE.
Import Qa35 QaAD.
Import QaTz Qef Qbh QeH.
Import Qbk Qmg QaK.
Import Qdh QaG Qam.
Import Qb8 Qa3 Qia QaPN Qacx QbcY QuG Qgh Qc5 Qvx QnI Q0i.
Import QaN QaF Qct Qaq Qads QKc QbL.
Import QwC QoK Qp9 Qnc QgD Qcq QdR.
 
Theorem rollback_parent_joint {F}(s t:state 64 F)child floor account storage parent previous k bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s floor child account storage ->child_message_links s child msg ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->buffered_stack s parent previous ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(rollback_child_call,s)=(None,t) ->source_work statement_steps rollback_child_call s=Some k ->
k<=2+paired_access_quote(memory s)child /\joint_live bs pl rows n bo arr tx log builder msg fence first t /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
(forall v,frame_record v ->child_message_links s v msg ->child_message_links t v msg).
Proof.
intros M Ch (Low & Roof & _) Access Links Fp Prev Gap Parent (Stack & Buffer) Ix E W.
destruct(lookup_layout_exists s bs pl rows n bo arr tx log builder msg fence first Ix)
as(hp & old & fresh & warm & Layout & ((_ & Cache & Idx) & Order)).
pose proof Layout as(H & Al & Hi & _ & _ & _ & Msg & Top & _ & _ & _ & _ & Warm & Gr & _).
destruct(rollback_warm_members s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> & AR & SR).
destruct Access as(A & B & A20 & S52 & _ & _ & Away & _).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(changed_rollback_call s t child hp account storage k M Ch ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) A B A20 S52 AR SR Away E W)as(Price & AT & ST & Write).
pose proof(fun key=>rollback_call_globals s t None key(proj1 M) E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
destruct(rollback_lookup_layout s t bs pl rows n bo arr tx log builder msg fence first hp old fresh account storage Layout Keys Dom Byte Write AT ST)as(New & Keep).
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys;exact H).
destruct(cold_layout_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh [account;storage] Layout H Ptr (N.le_refl _) Cache Idx Dom Byte Keep)as(Ct & It).
assert(Slots:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Fit;unfold load_table;rewrite Keep;[reflexivity|right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(High:forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
{ intros addr Above;apply Write;intros[In|In];[apply(truncate_cells_below s hp account AR)in In|apply(truncate_cells_below s hp storage SR)in In];lia. }
assert(Fields:forall i,i<=272 ->gas_cell t parent i=gas_cell s parent i).
{ intros i Small;unfold gas_cell;apply High;destruct Fp as(Base & Fit & _).
change(w2n parent+280<=2965299200)in Fit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(St:startup_stack t parent previous).
{ destruct Stack as(Ev & Cur & (e & Empty) & base & h & cap & fp & top & Facts).
split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists e;now rewrite Keys|]]].
exists base,h,cap,fp,top;rewrite (Fields 8 ltac:(lia)),(Fields 16 ltac:(lia)),(Fields 232 ltac:(lia)),!Keys;exact Facts. }
assert(Bt:placed_frame_buffer t parent).
{ apply(buffer_fields_transfer s t parent (Keys _));[intros i I;apply Fields;unfold buffer_offset in I;lia|exact Buffer]. }
assert(Pt:child_message_links t parent msg).
{ destruct Parent as(PA & PK);unfold child_message_links;rewrite !Slots by lia.
split;unfold load_table in *;unfold gas_cell in Fields;rewrite Fields by lia;assumption. }
assert(T:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,[account;storage];exact New).
destruct Links as(AA & AK).
assert(LA:warm_link_at t msg 152).
{ exists hp,account;split;[rewrite load_cell_word,Slots by lia;now rewrite A,AA|exact AT]. }
assert(LK:warm_link_at t msg 160).
{ exists hp,storage;split;[rewrite load_cell_word,Slots by lia;now rewrite B,AK|exact ST]. }
destruct(warm_links_root_memory t parent bs pl rows n bo arr tx log builder msg fence first T Fp Pt LA LK)as(a & b & G).
split;[exact Price|split].
2:{ split;[exact High|].
intros v (Base & Fit & _) (Va & Vk).
change(w2n v+280<=2965299200)in Fit.
unfold child_message_links;rewrite !Slots by lia.
split;unfold load_table in *;rewrite High by
(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);assumption. }
split;[split;[exact(conj T(conj Ct It))|unfold ordered_message_handles in *;now rewrite !Slots by lia]|split].
- exists parent,previous,a,b;exact(conj Fp(conj Prev(conj Gap(conj St G)))).
- exists parent,previous;exact(conj Fp(conj Gap(conj St Bt))).
Qed.
Import QvD.
 
End QdhK.
